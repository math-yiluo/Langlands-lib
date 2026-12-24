import Langlands.Stabilization.Elliptic.DualRealization.Galois
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.Stabilization.Elliptic.DualIsomorphismRealization
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Realization of matrix conjugations of L-groups by isomorphisms of quasi-split groups -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

section Pullback

/-- Pullback on complex dual tori is contravariantly functorial. -/
theorem dualPullback_comp {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F H₁) (b : Choice F H₂) (c : Choice F H₃)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ⟶
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    (g : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ⟶
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus) (z : TorusDualPoints c) :
    dualPullback a b f (dualPullback b c g z) = dualPullback a c (f ≫ g) z :=
  MonoidHom.ext fun t => by
    show z (ofAdd ((t.toAdd ≫ f) ≫ g)) = z (ofAdd (t.toAdd ≫ f ≫ g))
    rw [Category.assoc]

/-- Pullback along the identity is the identity. -/
theorem dualPullback_id {H₁ : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F H₁)
    (z : TorusDualPoints a) : dualPullback a a (𝟙 _) z = z :=
  MonoidHom.ext fun t => by
    show z (ofAdd (t.toAdd ≫ 𝟙 _)) = z t
    rw [Category.comp_id, ofAdd_toAdd]

end Pullback

section Transport

variable {H H' : GroupScheme (Spec (CommRingCat.of F))}

/-- The maximal torus of `b`, embedded into `H'` through an isomorphism `e : H ≅ H'`, together
with the derived subgroup and simply connected cover of a choice `c` for `H'`. -/
def transportChoice (b : Choice F H) (e : H ≅ H') (c : Choice F H') : Choice F H' :=
  ⟨b.torus, b.inclusion ≫ e.hom, b.isMaximal.comp_iso e, c.derived, c.cover,
    c.derivedInclusion, c.covering, c.isCover⟩

/-- A geometric conjugation comparison of maximal tori of `H` is carried by an isomorphism
`e : H ≅ H'` to a comparison of the transported torus with a maximal torus of `H'` matched by
`e` with the target torus. -/
theorem isConjugationComparison_transportChoice (e : H ≅ H') {a b : Choice F H}
    {a' : Choice F H'} (τ : a.torus ≅ a'.torus)
    (hτ : a.inclusion ≫ e.hom = CommGroupScheme.groupHom τ.hom ≫ a'.inclusion) (c : Choice F H')
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (φ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (h : b.IsConjugationComparison K a g φ) :
    (transportChoice b e c).IsConjugationComparison K a'
      (g ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map e.hom).hom.hom)
      (φ ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso τ) := by
  have h' : (GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso g).hom =
      CommGroupScheme.groupHom φ.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion := h
  show (GroupScheme.baseChange (algebraBaseMap F K)).map (b.inclusion ≫ e.hom) ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj H').innerIso
        (g ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map e.hom).hom.hom)).hom =
      CommGroupScheme.groupHom
        (φ.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map τ.hom) ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map a'.inclusion
  rw [Functor.map_comp, Category.assoc, ← Langlands.GroupScheme.innerIso_hom_comp,
    ← Category.assoc, h', Category.assoc, ← Functor.map_comp, hτ, Functor.map_comp,
    ← Category.assoc]
  rfl

/-- Suppose that `e : H ≅ H'` carries a maximal torus `a` of `H` onto a maximal torus `a'` of
`H'` through `τ`, and that a matrix `A₁`, lying in the coset of `x` by the dual group of `H'`,
conjugates the dual embedding at `a`, pulled back along `τ`, into the dual embedding at `a'`.
Then `e` realizes `x` on all maximal tori. -/
theorem torusRealization_of_comparison (hG : IsConnectedReductive H)
    {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (e : H ≅ H')
    (x : ComplexGL n)
    (hx : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ↔
      x * g * x⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (a : Choice F H) (a' : Choice F H') (τ : a.torus ≅ a'.torus)
    (hτ : a.inclusion ≫ e.hom = CommGroupScheme.groupHom τ.hom ≫ a'.inclusion)
    (A₁ : ComplexGL n) (hA₁ : A₁ * x⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (hj : ∀ z', A₁ * M.embed a (dualPullback a a'
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map τ.hom) z') * A₁⁻¹ =
      M'.embed a' z') :
    TorusRealization M M' e x := by
  intro b
  have hGK := connectedReductiveFieldExtensionStatement F K H hG
  have : Smooth H.X.hom := hG.smooth
  have : IsAffineHom H.X.hom := hG.isAffineHom
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := hGK.smooth
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom :=
    hGK.isAffineHom
  have : ConnectedSpace ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.left :=
    hGK.connectedSpace
  have hbK := (maximalTorusBaseChange F K H b.torus b.inclusion b.isMaximal.1
    b.isMaximal.2.1).mp b.isMaximal
  have haK := (maximalTorusBaseChange F K H a.torus a.inclusion a.isMaximal.1
    a.isMaximal.2.1).mp a.isMaximal
  obtain ⟨g, φ, hgφ⟩ := maximalTorusConjugacy K ((GroupScheme.baseChange (algebraBaseMap F K)).obj H)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus)
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map b.inclusion)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) hbK haK
  obtain ⟨u, hu, huj⟩ := (M.compare b a φ).mp ⟨g, hgφ⟩
  obtain ⟨u', hu', hu'j⟩ := (M'.compare (transportChoice b e a') a'
    (φ ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso τ)).mp
    ⟨_, isConjugationComparison_transportChoice e τ hτ a' g φ hgφ⟩
  refine ⟨transportChoice b e a', Iso.refl b.torus, (Category.id_comp _).symm,
    u' * (A₁ * x⁻¹) * (x * u⁻¹ * x⁻¹), mul_mem (mul_mem hu' hA₁) ((hx _).mp (inv_mem hu)),
    fun Z => ?_⟩
  let ψ := φ ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso τ
  let z' := dualPullback a' (transportChoice b e a') ψ.inv Z
  let z := dualPullback a (transportChoice b e a') φ.inv Z
  have h2 : dualPullback (transportChoice b e a') a' ψ.hom z' = Z := by
    rw [dualPullback_comp, Iso.hom_inv_id]
    exact dualPullback_id _ _
  have h3 : dualPullback a a' ((CommGroupScheme.baseChange (algebraBaseMap F K)).map τ.hom) z' =
      z := by
    rw [dualPullback_comp]
    congr 1
    simp [ψ]
  have h4 : dualPullback b a φ.hom z = dualPullback b (transportChoice b e a')
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (Iso.refl b.torus).hom) Z := by
    rw [dualPullback_comp, Iso.hom_inv_id, Iso.refl_hom, CategoryTheory.Functor.map_id]
  show u' * (A₁ * x⁻¹) * (x * u⁻¹ * x⁻¹) * (x * M.embed b (dualPullback b (transportChoice b e a')
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map (Iso.refl b.torus).hom) Z) * x⁻¹) *
      (u' * (A₁ * x⁻¹) * (x * u⁻¹ * x⁻¹))⁻¹ = M'.embed (transportChoice b e a') Z
  rw [← h4, ← huj z, ← h2, ← hu'j z', ← hj z', h3]
  group

end Transport

section Main

/-- Given the conjugacy of maximal matrix tori and the realization of based Galois-equivariant
root-datum isomorphisms by quasi-split groups, every matrix conjugating the L-group of `H` onto
that of `H'` is realized on maximal tori by an isomorphism `H ≅ H'`. -/
theorem exists_torusRealization (h1 : StandardModel.MatrixMaximalTorusConjugacyStatement)
    (h2 : GroupScheme.QuasiSplitPinnedRealizationStatement.{0}) [NumberField F]
    {H H' : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (hqs : IsQuasiSplit H) (hqs' : IsQuasiSplit H')
    (M : DualModel F H ⟨n, 𝒢, c⟩) (M' : DualModel F H' ⟨n, 𝒢', c'⟩) (x : ComplexGL n)
    (hx : ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) Γ x) • 𝒢 = 𝒢') :
    ∃ e : H ≅ H', TorusRealization M M' e x := by
  have hG := hqs.isConnectedReductive
  have hG' := hqs'.isConnectedReductive
  have : IsAffineHom H.X.hom := hG.isAffineHom
  have : IsAffineHom H'.X.hom := hG'.isAffineHom
  have : Smooth H.X.hom := hG.smooth
  have : Smooth H'.X.hom := hG'.smooth
  obtain ⟨d, hd, hθ⟩ := exists_basedPinning hqs
  obtain ⟨d', hd', hθ'⟩ := exists_basedPinning hqs'
  have hdual := M.isDual (choiceOfTorus hG d.torus d.inclusion hd)
  have hdual' := M'.isDual (choiceOfTorus hG' d'.torus d'.inclusion hd')
  obtain ⟨p, w, hp⟩ := hdual.2.2.1
  obtain ⟨p', w', hp'⟩ := hdual'.2.2.1
  have : Module.Free ℤ ((choiceOfTorus hG d.torus d.inclusion hd).lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).1
  have : Module.Finite ℤ ((choiceOfTorus hG d.torus d.inclusion hd).lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d.isSplitTorus).2
  have : Module.Free ℤ ((choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d'.isSplitTorus).1
  have : Module.Finite ℤ ((choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K) :=
    (IsSplitTorus.free_finite_cocharacterLattice d'.isSplitTorus).2
  obtain ⟨y, hy, ℓ, hyℓ⟩ := exists_latticeEquiv_of_conj_groups h1
    (X := (choiceOfTorus hG d.torus d.inclusion hd).lattice K)
    (X' := (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (G := (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual) (G' := (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    M'.algebraic c' x (dual_conj_iff hx) (Module.finBasis ℤ _) (Module.finBasis ℤ _)
    _ _ hdual.1 hdual'.1 p p' w w' hp hp' hdual.2.2.2.1 hdual'.2.2.2.1
  have hA : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ↔
      y * x * g * (y * x)⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual := fun g => by
    have e : y * x * g * (y * x)⁻¹ = y * (x * g * x⁻¹) * y⁻¹ := by group
    rw [e, dual_conj_iff (c := c) (c' := c') hx g]
    constructor
    · intro h
      exact mul_mem (mul_mem hy h) (inv_mem hy)
    · intro h
      have e2 : x * g * x⁻¹ = y⁻¹ * (y * (x * g * x⁻¹) * y⁻¹) * y := by group
      rw [e2]
      exact mul_mem (mul_mem (inv_mem hy) h) hy
  have hAσ : ∀ g σ, (g, σ) ∈ 𝒢 → (y * x * g * (y * x)⁻¹, σ) ∈ 𝒢' := fun g σ hg => by
    have hy1 : ((y, 1) : ComplexGL n × Γ) ∈ 𝒢' := hy
    have h3 := 𝒢'.mul_mem (𝒢'.mul_mem hy1 ((mem_conj_iff hx g σ).mp hg)) (𝒢'.inv_mem hy1)
    convert h3 using 1
    refine Prod.ext ?_ ?_ <;> simp [mul_assoc]
  have hℓ : ∀ z', y * x * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
      (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * (y * x)⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z' := fun z' => by
    rw [← hyℓ z']
    group
  obtain ⟨v, hv, ℓ₁, f, hvj, hf, hbase, hgal⟩ :=
    exists_based_equivariant hG d hd hθ hG' d' hd' hθ' M M' (y * x) hA hAσ ℓ hℓ
  obtain ⟨e, τ, hτ, hτν⟩ := h2 F K H H' d d' hθ f hbase hgal
  refine ⟨e, torusRealization_of_comparison hG M M' e x (dual_conj_iff hx)
    (choiceOfTorus hG d.torus d.inclusion hd) (choiceOfTorus hG' d'.torus d'.inclusion hd')
    τ hτ (v * (y * x)) ?_ fun z' => ?_⟩
  · have e1 : v * (y * x) * x⁻¹ = v * y := by group
    rw [e1]
    exact mul_mem hv hy
  · have hz : dualPullback (choiceOfTorus hG d.torus d.inclusion hd)
        (choiceOfTorus hG' d'.torus d'.inclusion hd')
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map τ.hom) z' =
        z'.comp (AddMonoidHom.toMultiplicative ℓ₁.toAddMonoidHom) := by
      refine MonoidHom.ext fun t => ?_
      show z' (ofAdd (t.toAdd ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map τ.hom)) =
        z' (ofAdd (ℓ₁ t.toAdd))
      congr 2
      have key : ∀ m, f.coweightEquiv.symm m = ℓ₁ m := fun m =>
        f.coweightEquiv.symm_apply_eq.mpr ((hf _).trans (ℓ₁.symm_apply_apply m)).symm
      exact (DFunLike.congr_fun hτν t.toAdd).trans (key _)
    exact (congrArg (fun w => v * (y * x) * M.embed (choiceOfTorus hG d.torus d.inclusion hd) w *
      (v * (y * x))⁻¹) hz).trans (hvj z')

end Main

/-- The conjugacy of maximal matrix tori and the realization of based Galois-equivariant
root-datum isomorphisms by quasi-split groups imply the realization of isomorphisms of matrix
L-groups by isomorphisms of quasi-split groups. -/
theorem dualIsomorphismRealization_of_statements
    (h1 : StandardModel.MatrixMaximalTorusConjugacyStatement)
    (h2 : GroupScheme.QuasiSplitPinnedRealizationStatement.{0}) :
    DualIsomorphismRealizationStatement :=
  fun hqs hqs' M M' x hx => exists_torusRealization h1 h2 hqs hqs' M M' x hx

end Langlands.Stabilization.Elliptic.DualRealization
