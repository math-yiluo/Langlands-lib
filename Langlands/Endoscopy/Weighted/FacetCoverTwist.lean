import Langlands.Endoscopy.Weighted.FacetCoverDiscrepancy
import Langlands.Endoscopy.Weighted.FacetCoverAverage
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # A locally constant correction for Galois transport -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {I : Type i} [Finite I]
  {β : Module.Basis I ℤ (Chart.corootModule R)} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {J : GroupScheme (Spec (CommRingCat.of F))} {p : J ⟶ C.G}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'} {E : Chart R Q}
  {J' : GroupScheme (Spec (CommRingCat.of L))} {p' : J' ⟶ E.G}
  (S : C.CoverGenerators p β) (T : E.CoverGenerators p' β)

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L
local notation "Ψ" => C.p.toSplitPinning.rootDatum
local notation "ι" => C.p.toSplitPinning.rootIndex
local notation "Γ" => Gal(K/F)
local notation "Γ'" => Gal(K'/L)

variable {S T} (h : Signs S T) (m : Link S T)
variable {t : Transport R k} (hC : C.Realizes t) (hE : E.Realizes t)
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom J'.X.hom] [Smooth J'.X.hom]

include h hC hE in
/-- The twisted Galois equivariance of the homomorphism on the tracked group. -/
theorem correction {n : ℕ} (hp : WaldspurgerGood n (ringChar k)) (hr : Module.finrank ℤ D.X ≤ n) :
    ∃ b : TwistedConjugacy.Cocycle Γ' (Points K' J'),
      IsLocallyConstant b.val ∧ (∀ δ, b.val δ ∈ (principal T).range) ∧
      (∀ δ ∈ B'.tameField.fixingSubgroup, b.val δ = 1) ∧
      ∀ (τ : TameOperator k) (σ : Γ) (δ : Γ'), τ.RealizedBy B σ → τ.RealizedBy B' δ →
        ∀ x y : m.M, y.val = σ • x.val → m.φ y = b.val δ * (δ • m.φ x) * (b.val δ)⁻¹ := by
  let := Ngo.finite_weylGroup (Ψ)
  choose s hs using fun δ : Γ' => B.operatorOf_surjective (B'.operatorOf δ)
  have hs' (δ : Γ') : (B'.operatorOf δ).RealizedBy B (s δ) := by
    rw [← hs]; exact B.operatorOf_realizedBy _
  have mem (σ : Γ) (x : m.M) : σ • x.val ∈ m.M := by
    obtain ⟨δ, he⟩ := B'.operatorOf_surjective (B.operatorOf σ)
    have hd : (B.operatorOf σ).RealizedBy B' δ := he ▸ B'.operatorOf_realizedBy δ
    obtain ⟨y, hy, -⟩ := discrepancy h m hC hE (B.operatorOf_realizedBy σ) hd x
    exact hy ▸ y.property
  let act (σ : Γ) : m.M →* m.M := {
    toFun := fun x => ⟨σ • x.val, mem σ x⟩
    map_one' := Subtype.ext (smul_one σ)
    map_mul' := fun x y => Subtype.ext (smul_mul' σ x.val y.val) }
  let U (δ : Γ') : m.M →* Points K' J' := m.φ.comp (act (s δ))
  have action (σ : Γ) (δ : Γ') (e : B.operatorOf σ = B'.operatorOf δ) (x : m.M) :
      m.φ (act σ x) = U δ x := by
    have hσ : (B'.operatorOf δ).RealizedBy B σ := by rw [← e]; exact B.operatorOf_realizedBy σ
    have hfix := (link_wild m hC hE x).1 _ (mem_fixing_of_realizedBy hσ (hs' δ))
    change m.φ (act σ x) = m.φ (act (s δ) x)
    apply congrArg m.φ
    apply Subtype.ext
    change σ • x.val = s δ • x.val
    rw [mul_smul] at hfix
    exact (smul_inv_smul (s δ) (σ • x.val)).symm.trans (congrArg (s δ • ·) hfix)
  have hlc (x : m.M) : IsLocallyConstant (fun δ => U δ x) := by
    have hl : IsLocallyConstant (fun σ => act σ x) :=
      IsLocallyConstant.desc _ Subtype.val (LocalDuality.InnerFormGalois.isLocallyConstant_smul x.val)
        Subtype.val_injective
    exact B.locallyConstant_of_operatorOf_eq B' (hl.comp m.φ) (fun σ δ e => action σ δ e x)
  have hagree (δ : Γ') (x : m.M) (hx : m.q x = 1) : U δ x = δ • m.φ x := by
    obtain ⟨a, ha, ha'⟩ := m.ker x hx
    obtain ⟨y, hy, hy'⟩ := transport_torus m hC hE (hs' δ) (B'.operatorOf_realizedBy δ) a
    rw [ha] at hy
    rw [← ha']
    exact (congrArg m.φ (show act (s δ) x = y from Subtype.ext hy.symm)).trans hy'
  have hd (δ : Γ') (x : m.M) : U δ x * (δ • m.φ x)⁻¹ ∈ (principal T).range := by
    obtain ⟨y, hy, hy'⟩ := discrepancy h m hC hE (hs' δ) (B'.operatorOf_realizedBy δ) x
    rwa [show y = act (s δ) x from Subtype.ext hy] at hy'
  have hmul (δ ρ : Γ') (x : m.M) : ∃ y, m.φ y = U ρ x ∧ U δ y = U (δ * ρ) x := by
    refine ⟨act (s ρ) x, rfl, ?_⟩
    rw [← action _ _ (B.operatorOf_mul_eq B' (hs δ) (hs ρ))]
    change m.φ (act (s δ) (act (s ρ) x)) = _
    exact congrArg m.φ (Subtype.ext (mul_smul (s δ) (s ρ) x.val).symm)
  have hk (x : m.M) (hx : m.q x = 1) (a) : m.φ x * principal T a = principal T a * m.φ x := by
    obtain ⟨y, -, hy⟩ := m.ker x hx
    rw [← hy]
    exact principal_commutes T _ _
  obtain ⟨b, hb, hl, hb', hw, hf⟩ := twist m.q (principal T) m.φ U m.surj (principal_inj T)
    (principal_pow (weyl_coprime C hp hr))
    (fun x a => (Subgroup.mem_normalizer_iff.mp (principal_normal h m x) _).mp ⟨a, rfl⟩)
    hk (invariant_trivial h m hp hr) (principal_stable T hE) hagree hd hmul hlc
    (fun x => LocalDuality.InnerFormGalois.isLocallyConstant_smul (m.φ x))
  refine ⟨⟨b, hb⟩, hl, hb', ?_, ?_⟩
  · intro δ hδ
    apply hw δ
    intro x
    have hu : (⟨1, 1⟩ : TameOperator k).RealizedBy B' δ := by
      rw [IntermediateField.mem_fixingSubgroup_iff] at hδ
      exact (TransportGeneration.realizedBy_congr (B := B') (g := δ) (g' := 1)
        (fun z => hδ z.val z.property)).mpr TransportGeneration.realizedBy_one
    have e := (B.operatorOf_eq TransportGeneration.realizedBy_one).trans (B'.operatorOf_eq hu).symm
    rw [← action _ δ e, (link_wild m hC hE x).2 δ hδ]
    exact congrArg m.φ (Subtype.ext (one_smul Γ x.val))
  · intro τ σ δ hσ hδ x y hy
    have e := (B.operatorOf_eq hσ).trans (B'.operatorOf_eq hδ).symm
    rw [show y = act σ x from Subtype.ext hy, action σ δ e]
    exact hf δ x

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
