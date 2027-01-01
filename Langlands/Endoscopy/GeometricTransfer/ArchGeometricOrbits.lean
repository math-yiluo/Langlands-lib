import Langlands.Endoscopy.GeometricTransfer.ArchCentralizerOrbits
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteProof
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.Torus.CentralRigidityReduction

/-! # Rational conjugacy representatives in a geometric semisimple class -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped SimultaneousTransfer.PointInstances

universe u
section Field
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G}
local notation "K" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Finite Galois cohomology with genuine cocycles in rational coordinates. -/
theorem local_finite_h1 [CharZero F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hF : (∃ (v : ValuativeRel F) (t : TopologicalSpace F),
        @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) : HasFiniteGaloisH1 F K G := by
  classical
  let e := baseChangeCoeffEquiv F K G
  obtain ⟨n, r, hr⟩ := LocalDuality.innerFormH1Finite F K hF G G 0
    CentralRigidity.isCentral_zero (fun _ => 1) (IsLocallyConstant.const _) (by
      intro σ τ
      exact ⟨1, by rw [map_one, smul_one, inv_one, one_mul, one_mul]⟩)
  let R (i : Fin n) (c : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K G)) :=
    ∃ t : rationalPoints (baseChanged F K G), ∀ σ,
      c σ = t⁻¹ * e.symm (r i σ) * rationalConjugate F K G σ t
  have cover (c) (hc : IsFiniteGaloisCocycle F K G c) : ∃ i, R i c := by
    let b : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (G.affinePoints (CommAlgCat.of F K)) :=
      ⟨fun σ => e (c σ), by
        intro σ τ
        change e (c (σ * τ)) = e (c σ) * σ • e (c τ)
        rw [hc.1, map_mul]
        exact congrArg (e (c σ) * ·) (baseChangeCoeffEquiv_rationalConjugate F K G σ (c τ))⟩
    have hb : IsLocallyConstant b.val := by
      apply (LocalDuality.continuousFiniteRecovery F K G b).1.mpr
      simpa only [b, e, MulEquiv.symm_apply_apply] using hc
    obtain ⟨i, g, hg⟩ := hr b.val hb (fun σ τ => by simpa using b.property σ τ)
    refine ⟨i, e.symm g, fun σ => ?_⟩
    apply e.injective
    simp only [e, map_mul, map_inv, baseChangeCoeffEquiv_rationalConjugate,
      MulEquiv.apply_symm_apply]
    change b.val σ = g⁻¹ * r i σ * σ • g
    simpa only [one_mul, inv_one, mul_one] using hg σ
  let I := {i : Fin n // ∃ c, IsFiniteGaloisCocycle F K G c ∧ R i c}
  choose d hd t ht using fun i : I => show ∃ c, IsFiniteGaloisCocycle F K G c ∧
    ∃ t, ∀ σ, c σ = t⁻¹ * e.symm (r i.val σ) * rationalConjugate F K G σ t from i.property
  let f := Fintype.equivFin I
  refine ⟨_, d ∘ f.symm, fun j => hd _, fun c hc => ?_⟩
  obtain ⟨i, g, hg⟩ := cover c hc
  let j : I := ⟨i, c, hc, g, hg⟩
  refine ⟨f j, (t j)⁻¹ * g, fun σ => ?_⟩
  rw [Function.comp_apply, f.symm_apply_apply, ht, hg, map_mul, map_inv]
  change _ = _ * ((t j)⁻¹ * e.symm (r i σ) * _) * _
  group

theorem mem_geometricClass_iff : q ∈ geometricClass α p ↔ geometricConjugate α p q := by
  rw [StableRepresentatives.geometricConjugate_iff]
  exact exists_congr fun _ => eq_comm

/-- Transport the preserved Borel pair across the geometric conjugator. -/
theorem geometric_semisimple (hp : TwistedSemisimple α p) (h : geometricConjugate α p q) :
    TwistedSemisimple α q := by
  obtain ⟨x, hx⟩ := h
  let a := ((bc).obj G).innerIso x
  have hbase (s : rationalPoints G) : ((bc).mapIso (adjointAt α s)).hom =
      (adjointAt ((bc).mapIso α) (baseChangeBasePoint (toAlgebraicClosure F) G s)).hom := by
    rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
    rfl
  have ha : a.hom ≫ ((bc).mapIso (adjointAt α p)).hom =
      ((bc).mapIso (adjointAt α q)).hom ≫ a.hom := by
    rw [hbase, hbase, ← hx]
    exact (adjointAt_conj _ _ _).symm
  have ha' : a.inv ≫ ((bc).mapIso (adjointAt α q)).hom =
      ((bc).mapIso (adjointAt α p)).hom ≫ a.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨B, T, b, j, ⟨hb, hj, f, hf⟩, e, d, hbe, hjd⟩ := hp
  refine ⟨B, T, b ≫ a.inv, j ≫ a.inv,
    ⟨hb.comp_iso a.symm, hj.comp_iso a.symm, f, by rw [← Category.assoc, hf]⟩, e, d, ?_, ?_⟩
  · rw [Category.assoc, ha', ← Category.assoc, hbe, Category.assoc]
  · rw [Category.assoc, ha', ← Category.assoc, hjd, Category.assoc]

end Field

variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G}

/-- Finite rational representatives above a geometric semisimple class, including
all unipotent parts in the twisted centralizers. -/
def geometricRepresentatives (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    (p : rationalPoints G) (hp : TwistedSemisimple α p) :
    OrbitRepresentatives α (geometricClass α p) := by
  apply Classical.choice
  obtain ⟨A⟩ := exists_centralizer_model hG hp
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hZ : HasFiniteGaloisH1 F (AlgebraicClosure F) A.Z := by
    apply local_finite_h1
    right
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := F) with h | h
    · exact Or.inl ⟨RCLike.realRingEquiv h⟩
    · exact Or.inr ⟨RCLike.complexRingEquiv h⟩
  obtain ⟨n, s, hs, hc⟩ := StableRepresentatives.exists_finite_family α p A.represents hZ
  refine OrbitRepresentatives.ofSemisimple hG ha
    (fun q hq => geometric_semisimple hp (mem_geometricClass_iff.mp hq)) (finite_range s) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact mem_geometricClass_iff.mpr (hs i)
  · intro q hq
    obtain ⟨i, g, hg⟩ := hc q (mem_geometricClass_iff.mp hq)
    exact ⟨s i, mem_range_self i, g, Subgroup.mem_top _, hg⟩

end Langlands.Endoscopy.GeometricTransfer
