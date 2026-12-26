import Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement
import Langlands.Stabilization.Elliptic.DualRealization.Assembly
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationProof
import Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer

/-! # Quasi-split groups with the same dual group and dense outer comparison -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter DualRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace DualRealization

/-- A pair of lifts inducing the same outer action gives a matching lift for every
source representative. The new lift induces exactly the same action on the kernel. -/
theorem exists_matching_lift {B Δ : Type*} [Group B] [Group Δ]
    {U V : Subgroup (B × Δ)} (he : ∀ b : B, (b, (1 : Δ)) ∈ U ↔ (b, (1 : Δ)) ∈ V)
    {σ : Δ} {a b h : B} (ha : (a, σ) ∈ U) (hb : (b, σ) ∈ V) (hh : (h, (1 : Δ)) ∈ U)
    (hc : ∀ x : B, (x, (1 : Δ)) ∈ U → a * x * a⁻¹ = b * h * x * (b * h)⁻¹)
    {g : B} (hg : (g, σ) ∈ U) :
    ∃ u : B, (u, σ) ∈ V ∧ ∀ x : B, (x, (1 : Δ)) ∈ U → u * x * u⁻¹ = g * x * g⁻¹ := by
  have hk : (g * a⁻¹, (1 : Δ)) ∈ V := by
    apply (he _).mp
    simpa using U.mul_mem hg (U.inv_mem ha)
  refine ⟨g * a⁻¹ * (b * h), ?_, fun x hx => ?_⟩
  · simpa using V.mul_mem hk (V.mul_mem hb ((he _).mp hh))
  · calc
      _ = g * a⁻¹ * (b * h * x * (b * h)⁻¹) * (g * a⁻¹)⁻¹ := by group
      _ = g * x * g⁻¹ := by rw [← hc x hx]; group

variable {F : Type} [Field F] [NumberField F]
  {G G' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType G'.X.hom]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Equivariance on inverses of a dense set suffices, by the open stabilizers of
the two geometric character lattices. -/
theorem equivariant_of_dense (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (d' : GaloisPinningData F K G') (hd' : IsMaximalTorus d'.inclusion)
    (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum)
    {Ξ : Set Γ} (hΞ : Dense Ξ)
    (hf : ∀ σ : Γ, σ⁻¹ ∈ Ξ → RootPairing.Equiv.comp f (d.galoisAction σ) =
      RootPairing.Equiv.comp (d'.galoisAction σ) f) (σ : Γ) :
    RootPairing.Equiv.comp f (d.galoisAction σ) =
      RootPairing.Equiv.comp (d'.galoisAction σ) f := by
  refine StarActionIndependence.equiv_ext_of_weightMap _ _ fun χ => ?_
  have h₁ := characterLattice.isOpen_setOf_galoisRepresentation_eq d.torus hd.1 χ
    (characterLattice.galoisRepresentation F K d.torus σ χ)
  have h₂ := characterLattice.isOpen_setOf_galoisRepresentation_eq d'.torus hd'.1
    (f.weightMap χ) (characterLattice.galoisRepresentation F K d'.torus σ (f.weightMap χ))
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := hΞ.exists_mem_open ((h₁.inter h₂).preimage continuous_inv)
    ⟨σ⁻¹, by simp⟩
  have h : f.weightMap ((d.galoisAction τ⁻¹).weightMap χ) =
      (d'.galoisAction τ⁻¹).weightMap (f.weightMap χ) :=
    congrArg (fun e => e.weightMap χ) (hf τ⁻¹ (by simpa using hτ))
  change f.weightMap ((d.galoisAction σ).weightMap χ) =
    (d'.galoisAction σ).weightMap (f.weightMap χ)
  rw [StarActionIndependence.galoisAction_weightMap_apply,
    StarActionIndependence.galoisAction_weightMap_apply] at h ⊢
  exact (congrArg f.weightMap hτ₁.symm).trans (h.trans hτ₂)

omit [NumberField F] in
/-- Transfer the normalizer action across the common kernel before comparing the
Galois actions. The two normalizing matrices then lie over the same Galois element
in the second L-group. -/
theorem exists_weyl_comp_of_outer (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion) {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩)
    (he : (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual = (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (A : ComplexGL n) (hA : A ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z')
    (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum)
    (hf : ∀ ν', f.coweightEquiv ν' = ℓ.symm ν') (σ : Γ)
    (ho : ∃ a b h : ComplexGL n, (a, σ⁻¹) ∈ 𝒢 ∧ (b, σ⁻¹) ∈ 𝒢' ∧
      h ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ∧
      ∀ x ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual, a * x * a⁻¹ = b * h * x * (b * h)⁻¹) :
    ∃ w ∈ d'.toSplitPinning.rootDatum.weylGroup,
      RootPairing.Equiv.comp f (d.galoisAction σ) =
        RootPairing.Equiv.comp (w * d'.galoisAction σ) f := by
  have hj := M.isDual (choiceOfTorus hG d.torus d.inclusion hd)
  obtain ⟨g, hg, hgj⟩ := hj.2.2.2.2.2 σ⁻¹
  obtain ⟨g', hg', hg'j⟩ :=
    (M'.isDual (choiceOfTorus hG' d'.torus d'.inclusion hd')).2.2.2.2.2 σ⁻¹
  obtain ⟨a, b, h, ha, hb, hh, hc⟩ := ho
  have hk : ∀ x : ComplexGL n, (x, (1 : Γ)) ∈ 𝒢 ↔ (x, (1 : Γ)) ∈ 𝒢' := fun x =>
    Iff.of_eq (congrArg (fun D : Subgroup (ComplexGL n) => x ∈ D) he)
  obtain ⟨u, hu, huj⟩ := exists_matching_lift hk ha hb hh hc hg
  have hA₁ : (A, (1 : Γ)) ∈ 𝒢' := hA
  have hdiff : g'⁻¹ * (A * u * A⁻¹) ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual := by
    change (g'⁻¹ * (A * u * A⁻¹), (1 : Γ)) ∈ 𝒢'
    simpa using 𝒢'.mul_mem (𝒢'.inv_mem hg')
      (𝒢'.mul_mem (𝒢'.mul_mem hA₁ hu) (𝒢'.inv_mem hA₁))
  refine exists_weyl_comp_of_normalizing hG d hd hG' d' hd' M M' A ℓ hℓ f hf
    (d.galoisAction σ) (d.galoisAction σ⁻¹) (d'.galoisAction σ) (d'.galoisAction σ⁻¹)
    (galoisAction_coweightEquiv_inv' d σ) (galoisAction_coweightEquiv_inv d' σ)
    (fun z => ?_) (fun z => ?_) hdiff
  · rw [huj _ (hj.2.1 ⟨z, rfl⟩), hgj z]
    exact congrArg _ (comp_galoisRepresentation_eq d σ⁻¹ z)
  · rw [hg'j z]
    exact congrArg _ (comp_galoisRepresentation_eq d' σ⁻¹ z)

end DualRealization

set_option maxHeartbeats 750000 in
/-- The common matrix dual group and the outer action on a dense set determine
the quasi-split group over a number field. -/
theorem dualGroupQuasiSplitDetermination : DualGroupQuasiSplitDeterminationStatement := by
  intro F _ _ G G' hqs hqs' n 𝒢 𝒢' c c' M M' he Ξ hΞ ho
  let K := AlgebraicClosure F
  let Δ := Gal(AlgebraicClosure F/F)
  let D := (⟨n, 𝒢, c⟩ : MatrixLGroup Δ).dual
  let D' := (⟨n, 𝒢', c'⟩ : MatrixLGroup Δ).dual
  change D = D' at he
  have hG := hqs.isConnectedReductive
  have hG' := hqs'.isConnectedReductive
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffineHom G'.X.hom := hG'.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : Smooth G'.X.hom := hG'.smooth
  obtain ⟨d, hd, hθ⟩ := exists_basedPinning hqs
  obtain ⟨d', hd', hθ'⟩ := exists_basedPinning hqs'
  let a := choiceOfTorus hG d.torus d.inclusion hd
  let a' := choiceOfTorus hG' d'.torus d'.inclusion hd'
  have hj := M.isDual a
  have hj' := M'.isDual a'
  obtain ⟨p, w, hp⟩ := hj.2.2.1
  obtain ⟨p', w', hp'⟩ := hj'.2.2.1
  have : Module.Free ℤ (a.lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).1
  have : Module.Finite ℤ (a.lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).2
  have : Module.Free ℤ (a'.lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d'.isSplitTorus).1
  have : Module.Finite ℤ (a'.lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d'.isSplitTorus).2
  obtain ⟨y, hy, ℓ, hyℓ⟩ := exists_latticeEquiv_of_conj_groups
    StandardModel.matrixMaximalTorusConjugacy
    (X := a.lattice K) (X' := a'.lattice K) (G := D) (G' := D')
    M'.algebraic c' 1 (fun g => by simp [he]) (Module.finBasis ℤ _) (Module.finBasis ℤ _)
    _ _ hj.1 hj'.1 p p' w w' hp hp' hj.2.2.2.1 hj'.2.2.2.1
  have hyD : ∀ g, g ∈ D ↔ y * g * y⁻¹ ∈ D' := by
    intro g
    rw [he]
    constructor
    · exact fun h => mul_mem (mul_mem hy h) (inv_mem hy)
    · intro h
      simpa [mul_assoc] using D'.mul_mem (D'.mul_mem (D'.inv_mem hy) h) hy
  have hℓ : ∀ z', y * M.embed a
      (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * y⁻¹ = M'.embed a' z' :=
    fun z' => by simpa only [one_mul, inv_one, mul_one] using hyℓ z'
  obtain ⟨f₀, hf₀⟩ := exists_rootPairingEquiv_of_conj hG d hd hG' d' hd' M M' y hyD ℓ hℓ
  obtain ⟨r, hr, hb⟩ := exists_weyl_comp_based d.toSplitPinning d'.toSplitPinning f₀
  obtain ⟨v, hv, hvj⟩ := exists_dual_comp_weyl hG d hd hG' d' hd' M M' y ℓ hℓ hr
  let f := RootPairing.Equiv.comp r f₀
  have hf : ∀ ν', f.coweightEquiv ν' = (ℓ.trans r.coweightEquiv.symm.toAddEquiv).symm ν' :=
    fun ν' => (coweightEquiv_comp_apply r f₀ ν').trans (hf₀ _)
  have hgal : ∀ σ, RootPairing.Equiv.comp f (d.galoisAction σ) =
      RootPairing.Equiv.comp (d'.galoisAction σ) f := by
    refine equivariant_of_dense d hd d' hd' f hΞ ?_
    intro σ hσ
    obtain ⟨u, hu, huσ⟩ := exists_weyl_comp_of_outer hG d hd hG' d' hd' M M' he (v * y)
      (mul_mem hv hy) _ hvj f hf σ (ho _ hσ)
    exact comp_eq_comp_of_weyl d.toSplitPinning d'.toSplitPinning f hb (hθ σ) (hθ' σ) hu huσ
  obtain ⟨e, _⟩ := quasiSplitPinnedRealization F K G G' d d' hθ f hb hgal
  exact ⟨e⟩

end Langlands.Stabilization.Elliptic
