import Langlands.Ngo.Local.WeilCentre
import Langlands.Ngo.Local.CentreEquivarianceProof
import Langlands.Ngo.Local.TameLeadingProof
import Langlands.Ngo.Local.TameBranchReductionProof

/-! # Proof of the comparison at an integral branch -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open CategoryTheory GroupScheme Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t r

variable (D : BasedDatum.{u,v,v})

theorem weilCentre_natural {R C : Type v} [CommRing R] [CommRing C] [Algebra R C]
    (ρ : D.datum.weylGroup →* (C →ₐ[R] C)) {A B : CommAlgCat.{v} (CommRingCat.of R)}
    (f : A ⟶ B) (χ : Multiplicative (D.X ⧸ Q D) →* Aˣ) :
    FixedWeil.map ρ (characterAction D.datum) f (weilCentre D ρ A χ) =
      weilCentre D ρ B ((Units.map f.hom.toMonoidHom).comp χ) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply Units.ext
  let a := (χ (ofAdd ((Q D).mkQ m.toAdd))).val
  change Algebra.TensorProduct.map (AlgHom.id R C) f.hom ((1 : C) ⊗ₜ[R] a) =
    (1 : C) ⊗ₜ[R] f.hom a
  simp

theorem weilBranchCharacter_centre {I : Type t} [Group I] (w : I →* D.datum.weylGroup)
    {R C K : Type v} [CommRing R] [CommRing C] [Algebra R C] [Field K] [Algebra R K]
    (ρ : D.datum.weylGroup →* (C →ₐ[R] C)) (p : C →ₐ[R] K)
    (hp : ∀ g ∈ w.range, ∀ b, p (ρ g b) = p b) (χ : Multiplicative (D.X ⧸ Q D) →* Kˣ) :
    weilBranchCharacter D w ρ p hp (weilCentre D ρ (CommAlgCat.of (CommRingCat.of R) K) χ) =
      χ.comp (restrictCentre D w).toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro m
  obtain ⟨x, hx⟩ := Coinvariants.mk_surjective (characterRep D w) m.toAdd
  rw [show m = ofAdd (Coinvariants.mk (characterRep D w) x) from congrArg ofAdd hx.symm]
  apply Units.ext
  let a := (χ (ofAdd ((Q D).mkQ x))).val
  change branchPoint p K ((1 : C) ⊗ₜ[R] a) = a
  simp

section

variable {R F C X : Type v} [CommRing R] [Field F] [Algebra R F]
    [CommRing C] [Algebra R C] [AddCommGroup X]
    {L : Type r} [Field L] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    (x : F ⊗[R] C →ₐ[F] L) (b : C →ₐ[R] integralClosure R L)
    (hb : ∀ z, (b z : L) = x (Algebra.TensorProduct.includeRight z))

include hb in
private theorem integral_tensor (z : C ⊗[R] R) :
    x (Algebra.TensorProduct.comm R C F
      (Algebra.TensorProduct.lTensor (S := C) C (Algebra.ofId R F) z)) =
        (b (Algebra.TensorProduct.rid R R C z) : L) := by
  induction z using TensorProduct.inductionOn with
  | tmul y a =>
    change x ((algebraMap R F a) ⊗ₜ[R] y) = _
    rw [Algebra.TensorProduct.rid_tmul, map_smul, Subalgebra.coe_smul, hb,
      ← mul_one (algebraMap R F a), ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    exact IsScalarTower.algebraMap_smul F a _
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

include hb in
theorem weilGenericEval_integral {W : Type u} [Group W]
    (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (q : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) R)) (m : Multiplicative X) :
    weilGenericEval ρ τ x (FixedWeil.map ρ τ
        (CommAlgCat.ofHom (R := CommRingCat.of R) (Algebra.ofId R F)) q) m =
      Units.map (integralClosure R L).val.toMonoidHom (branchUnits ρ τ b q m) :=
  Units.ext (integral_tensor x b hb (q.val m : C ⊗[R] R))

end

private theorem integral_class
    {K : Type v} {L : Type r} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L} {ζ : Kˣ}
    {σ : L ≃ₐ[LaurentSeries K] L}
    (hζ : IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L)) (hσ : IsGenerator c ζ σ)
    {I : Type t} [Group I] {w : I →* D.datum.weylGroup} {s : D.datum.weylGroup}
    (hs : Subgroup.zpowers s = w.range) (hn : s ^ Module.finrank (LaurentSeries K) L = 1)
    {j : CentreTorsionEquiv D w K}
    (hj : IsCentreTorsion D w s (Module.finrank (LaurentSeries K) L) ζ j)
    (p : Multiplicative D.X →* Lˣ)
    (a : Multiplicative D.X →* (integralClosure (PowerSeries K) L)ˣ)
    (χ : Multiplicative (characterRep D w).Coinvariants →* Kˣ)
    (ha : ∀ m, p m = integralUnit K L (a m))
    (hχ : ∀ x, χ (ofAdd (Coinvariants.mk (characterRep D w) x)) = tameResidue c (a (ofAdd x)))
    (y : D.Y) :
    tameRepresents c ζ s.val.weightMap p (D.datum.flip.toPerfPair y) ↔
      Coinvariants.mk (cocharacterRep D w) y =
        (j (diagonalComponentProjection K _ χ)).toAdd.val := by
  obtain ⟨f, hf, _⟩ := existsUnique_tameQuotient D hζ hσ hs hn
  let q := tameFixed D w s hs σ χ
  have hq (x : D.X) : q.val (ofAdd x) =
      tameConstant K L (χ (ofAdd (Coinvariants.mk (characterRep D w) x))) := rfl
  calc
    _ ↔ tameRepresents c ζ s.val.weightMap q.val (D.datum.flip.toPerfPair y) := by
      simp only [tameRepresents, ha, hq, (tame_integral_spec c _).1,
        (tame_integral_spec c _).2, (tame_constant_spec c _).1, (tame_constant_spec c _).2, hχ]
    _ ↔ _ := by
      rw [← hf.2.2, show f q = ofAdd (j (diagonalComponentProjection K _ χ)).toAdd.val from
        (tameFixed_class D hζ hs hn hf j.symm hj χ).symm, ofAdd.injective.eq_iff, eq_comm]

private theorem lift_component {K M : Type v} [Field K] [IsAlgClosed K] [AddCommGroup M]
    (z : DiagonalComponents K M) :
    ∃ χ : Multiplicative M →* (PowerSeries K)ˣ, diagonalComponentProjection K M
      ((Units.map (PowerSeries.constantCoeff : PowerSeries K →+* K).toMonoidHom).comp χ) = z := by
  obtain ⟨ψ, rfl⟩ := diagonalComponentProjection_surjective z
  refine ⟨(Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom).comp ψ, ?_⟩
  apply congrArg (diagonalComponentProjection K M)
  apply MonoidHom.ext
  intro m
  exact Units.ext (PowerSeries.constantCoeff_C (ψ m).val)

set_option maxHeartbeats 800000 in
theorem weilCentreComparison : WeilCentreStatement.{u,v,t,r} := by
  intro D
  refine ⟨fun ρ _ _ f χ => weilCentre_natural D ρ f χ, ?_⟩
  intro K L _ _ _ _ _ _ _ c ζ σ n hζ hσ I _ w s hs hn C _ _ ρ x b
  let _ := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
  intro k hb h τ res red ev Z B O sp
  let _ : NeZero n := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨j, hj, hu⟩ := existsUnique_centreTorsion D hs hn hζ
  refine ⟨j, ⟨hj, ?_⟩, fun j' hj' => hu j' hj'.1⟩
  have hv (q : FixedWeil.points ρ τ O) (y : D.Y) :
      tameRepresents c ζ s.val.weightMap (weilGenericEval ρ τ x (res q))
        (D.datum.flip.toPerfPair y) ↔
      Coinvariants.mk (cocharacterRep D w) y =
        (j (diagonalComponentProjection K B (ev (red q)))).toAdd.val := by
    apply integral_class D hζ hσ hs hn hj _ (branchUnits ρ τ b q)
    · exact weilGenericEval_integral x b hb ρ τ q
    · intro m
      exact DFunLike.congr_fun ((tameBranchReduction c k).2 ρ τ w.range b h q).1 (ofAdd m)
  have hz (χ : Multiplicative Z →* (PowerSeries K)ˣ) :
      ev (red (weilCentre D ρ O χ)) = (sp.comp χ).comp
        (restrictCentre D w).toAddMonoidHom.toMultiplicative := by
    dsimp only [red]
    rw [weilCentre_natural]
    exact weilBranchCharacter_centre D w ρ (k.comp b) h (sp.comp χ)
  refine ⟨hv, hz, ?_⟩
  intro f hf
  have hval (χ : Multiplicative Z →* (PowerSeries K)ˣ) :
      f (res (weilCentre D ρ O χ)) =
        centreToCoinvariants D w j (diagonalComponentProjection K Z (sp.comp χ)) := by
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w)
      (centreToCoinvariants D w j (diagonalComponentProjection K Z (sp.comp χ))).toAdd
    rw [← show ofAdd (Coinvariants.mk (cocharacterRep D w) y) =
        centreToCoinvariants D w j (diagonalComponentProjection K Z (sp.comp χ)) from
          congrArg ofAdd hy, hf, hv, hz]
    exact hy
  refine ⟨hval, fun m => ?_⟩
  have hm : coinvariantMap D w m = 0 ↔
      ∃ z, (centreToCoinvariants D w j z).toAdd = m := by
    rw [← centreTorsion_ker D hs hn hζ hj m, Subtype.ext_iff]
    rfl
  rw [hm]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨χ, hχ⟩ := lift_component z
    refine ⟨χ, ?_⟩
    rw [hval, show diagonalComponentProjection K Z (sp.comp χ) = z from hχ]
    exact congrArg ofAdd hz
  · rintro ⟨χ, hχ⟩
    rw [hval] at hχ
    exact ⟨_, congrArg toAdd hχ⟩

end Langlands.Ngo.Local
