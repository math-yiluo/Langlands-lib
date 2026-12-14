import Langlands.BaseChange.Unitary.SimilitudeEtalePairing
import Langlands.BaseChange.Unitary.SimilitudeFinitePlaceHaar
import Langlands.Algebra.AlgebraHomFiniteConjugacy

/-! # Unimodularity of restricted similitudes at arbitrary finite places

We apply the fixed subgroup argument of `SimilitudeFinitePlaceHaar` to the
full coefficient algebra, keeping all places above the given one together.
-/
noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure NumberField Topology
open Langlands.Aubert.General Langlands.BaseChange Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open Langlands.Shimura Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 2200

namespace Langlands.BaseChange.Unitary

section FinitePlace

variable {k : Type} [Field k] [NumberField k] (v : Langlands.Global.FinitePlace k)
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "F" => FiniteCompletion k v
private local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
local notation "P" => placeCompletion k (.inr v)
local notation "Gv" => PlaceGroupPoints k G (.inr v)
local notation "W" => Additive (lieKernel G F)
local notation "θ" f:max => G.affinePointsTarget (Iso.hom f) P

private local instance : NontriviallyNormedField F := FiniteCompletion.unramifiedBaseNormedField v
private local instance : @IsUltrametricDist F (FiniteCompletion.unramifiedBaseNormedField v).toDist :=
  FiniteCompletion.unramifiedBase_ultrametric v
private local instance :
    @CompleteSpace F (FiniteCompletion.unramifiedBaseNormedField v).toUniformSpace :=
  FiniteCompletion.unramifiedBase_complete v
private local instance : LocallyCompactSpace F := placeCompletion.locallyCompactSpace k (.inr v)
private local instance :
    @ProperSpace F (FiniteCompletion.unramifiedBaseNormedField v).toPseudoMetricSpace :=
  @ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    (FiniteCompletion.unramifiedBaseNormedField v) inferInstance
private local instance : SecondCountableTopology F := finiteCompletion_secondCountableTopology k v

omit [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem affinePointsTarget_refl :
    θ (Iso.refl G) = MonoidHom.id Gv := by
  apply MonoidHom.ext
  intro x
  exact Category.comp_id x

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem targetEquiv_refl (x : W) :
    Lie.targetEquiv (Iso.refl G) F x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.comp_id x.toMul.val

private theorem finitePlace_modularCharacter_twistedCentralizer
    (f : G ≅ G) (g : Gv) {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate)
    (hf : ∀ x y, B (Lie.targetEquiv f F x) (Lie.targetEquiv f F y) = B x y)
    (hAd : ∀ p : Gv, ∀ x y, B (adjoint G F p x) (adjoint G F p y) = B x y) :
    letI : LocallyCompactSpace (twistedCentralizer (θ f) g) :=
      (isClosed_twistedCentralizer (θ f) (G.continuous_affinePointsTarget P f.hom) g).locallyCompactSpace
    ∀ a : twistedCentralizer (θ f) g, modularCharacter a = 1 := by
  intro a
  let : LocallyCompactSpace (twistedCentralizer (G.affinePointsTarget f.hom (CommAlgCat.of k F)) g) :=
    (isClosed_twistedCentralizer (θ f) (G.continuous_affinePointsTarget P f.hom) g).locallyCompactSpace
  exact modularCharacter_twistedCentralizer_eq_one_of_pairing f hB hf hAd g a

private theorem finitePlace_modularCharacter
    {B : LinearMap.BilinForm F W} (hB : B.Nondegenerate)
    (hAd : ∀ p : Gv, ∀ x y, B (adjoint G F p x) (adjoint G F p y) = B x y)
    (g : Gv) : modularCharacter g = 1 := by
  let θ₁ := θ (Iso.refl G)
  let C := twistedCentralizer θ₁ 1
  have hC : ∀ x : Gv, x ∈ C := by
    intro x
    change x ∈ twistedCentralizer θ₁ 1
    rw [mem_twistedCentralizer, show θ₁ = MonoidHom.id Gv from affinePointsTarget_refl v]
    simp
  let e : Gv ≃ₜ* C :=
    { toFun := fun x => ⟨x, hC x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (rfl : x.val = x.val)
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_id.subtype_mk hC
      continuous_invFun := continuous_subtype_val }
  let : LocallyCompactSpace C := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  exact (modularCharacter_continuousMulEquiv e g).symm.trans
    (finitePlace_modularCharacter_twistedCentralizer v (Iso.refl G) 1 hB
      (fun x y => by rw [targetEquiv_refl v x, targetEquiv_refl v y]) hAd (e g))

end FinitePlace

section Similitude

variable {k B : Type} [Field k] [NumberField k] [Ring B] [Algebra k B]
  [IsSimpleRing B] {d : ℕ} (b : Module.Basis (Fin d) k B) (σ : AlgebraInvolution k B)
  (v : Langlands.Global.FinitePlace k)

open AlgebraInvolution.SchemeModel

local notation "F" => FiniteCompletion k v
private local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
local notation "Gₖ" => globalSimilitudeGroup b σ
local notation "Gv" => PlaceGroupPoints k Gₖ (.inr v)

private theorem semisimpleTensor (b₀ : Module.Basis (Fin d) k B) (S : Type) [Field S] [Algebra k S] :
    IsSemisimpleRing (S ⊗[k] B) := by
  let : FiniteDimensional k B := Module.Finite.of_basis b₀
  have h := (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing (R := B)).mpr
    (IsArtinianRing.of_finite k B)
  let Z := ↥(Subring.center B)
  let : Field Z := (IsSimpleRing.isField_center B).toField
  let : Algebra k Z := (Subalgebra.center k B).algebra
  let : FiniteDimensional k Z := inferInstanceAs (Module.Finite k (Subalgebra.center k B))
  let : Algebra.FormallyEtale k Z := Algebra.FormallyEtale.of_isSeparable k Z
  exact Langlands.Algebra.semisimpleScalarExtension k S B h (Or.inr (by
    change Algebra.Etale k Z
    exact ⟨‹Algebra.FormallyEtale k Z›, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩))
variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
  (a : L ≃ₐ[k] L)

local notation "Hₖ" => restrictedSimilitudeGroup b σ L
local notation "Hv" => PlaceGroupPoints k Hₖ (.inr v)
local notation "f" => (unitGaloisAut k L Gₖ a).asIso
local notation "θv" => GroupScheme.affinePointsTarget Hₖ (f).hom (placeCompletion k (.inr v))
local notation "WH" => Additive (lieKernel Hₖ F)

private local instance : IsAffine (Hₖ).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L Gₖ
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L Gₖ).X
private local instance : IsAffineHom (Hₖ).X.hom := by
  have : IsAffine (Spec (CommRingCat.of k)) := inferInstance
  exact isAffineHom_of_isAffine (Hₖ).X.hom
private local instance : LocallyOfFiniteType (Hₖ).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L Gₖ
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L Gₖ
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L Gₖ).X
private local instance : IsTopologicalGroup Hv :=
  (Hₖ).affinePointsIsTopologicalGroup (placeCompletion k (.inr v))
private local instance : LocallyCompactSpace Hv :=
  (Hₖ).affinePointsLocallyCompactSpace (placeCompletion k (.inr v))
private local instance : T2Space Hv := (Hₖ).affinePointsT2Space (placeCompletion k (.inr v))

/-- The generator on the full finite étale coefficient algebra at a completion. -/
def similitudeFiniteTensorAut : F ⊗[k] L ≃ₐ[F] F ⊗[k] L where
  __ := (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[k] F) a).toRingEquiv
  commutes' x := by
    change x ⊗ₜ[k] a 1 = x ⊗ₜ[k] (1 : L)
    rw [_root_.map_one]

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The restricted group and the centralizers twisted by any coefficient
automorphism are unimodular, including at places with several extensions. -/
theorem finitePlace_etaleSimilitude_modularCharacter_eq_one :
    (∀ u : Hv, modularCharacter u = 1) ∧
      ∀ u : Hv,
        letI : LocallyCompactSpace (twistedCentralizer θv u) :=
          (isClosed_twistedCentralizer θv
            ((Hₖ).continuous_affinePointsTarget (placeCompletion k (.inr v)) (f).hom)
              u).locallyCompactSpace
        ∀ z : twistedCentralizer θv u, modularCharacter z = 1 := by
  let S := F ⊗[k] L
  let : FiniteDimensional k B := Module.Finite.of_basis b
  let : FiniteDimensional F S := by unfold S; infer_instance
  let : FiniteDimensional F (S ⊗[k] B) := Module.Finite.trans S (S ⊗[k] B)
  have : Algebra.FormallyUnramified k L := Algebra.FormallyUnramified.of_isSeparable k L
  have : IsReduced S := Algebra.FormallyUnramified.isReduced_of_field F S
  have : IsArtinianRing S := IsArtinianRing.of_finite F S
  have : IsSemisimpleRing S := IsArtinianRing.isSemisimpleRing_of_isReduced S
  have : IsSemisimpleRing (F ⊗[k] B) := semisimpleTensor b F
  have : IsSemisimpleRing (S ⊗[F] (F ⊗[k] B)) :=
    Langlands.Algebra.isSemisimpleRing_tensor_of_finiteReduced F S (F ⊗[k] B)
  let cancel : S ⊗[F] (F ⊗[k] B) ≃ₐ[F] S ⊗[k] B :=
    AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange k F F S B).symm
      (by simp [Algebra.TensorProduct.one_def]) <|
        LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp)
  have : IsSemisimpleRing (S ⊗[k] B) :=
    cancel.toRingEquiv.isSemisimpleRing
  let e : F ⊗[k] L ≃ₐ[F] S := AlgEquiv.refl
  let m := restrictedTangentPointModel b σ e
  have h : Function.Injective (algebraMap S (S ⊗[k] B)) :=
    Algebra.TensorProduct.includeLeft_injective (A := S) (S := k) (algebraMap k B).injective
  have hB := m.etalePairing_nondegenerate h
  have hAd (g : Hv) := m.etalePairing_adjoint h g
  let gal := similitudeFiniteTensorAut v a
  have he (x : F) (y : L) : e (x ⊗ₜ[k] a y) = gal (e (x ⊗ₜ[k] y)) := rfl
  have hdual (x : WH) := restrictedTangentPointModel_dual_galois b σ e a gal he x.toMul.val
  have hf (x y : WH) :
      m.etalePairing h (Lie.targetEquiv f F x) (Lie.targetEquiv f F y) = m.etalePairing h x y :=
    m.etalePairing_coefficient h gal x y _ _ (hdual x) (hdual y)
  exact ⟨finitePlace_modularCharacter (G := Hₖ) v hB hAd,
    fun u => finitePlace_modularCharacter_twistedCentralizer (G := Hₖ) v f u hB hf hAd⟩

end Similitude
end Langlands.BaseChange.Unitary
