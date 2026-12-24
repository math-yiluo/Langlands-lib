import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.Stabilization.Elliptic.DualRealization.BasedCorrection

/-! # Based Galois-equivariant root datum equivalence from a matrix conjugation -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section RootData

variable {J J' M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N']

/-- An equivalence of root data is determined by its coweight map. -/
theorem equiv_eq_of_coweightEquiv {P : RootDatum J M N} {P' : RootDatum J' M' N'}
    (e₁ e₂ : RootPairing.Equiv P P') (h : ∀ ν, e₁.coweightEquiv ν = e₂.coweightEquiv ν) :
    e₁ = e₂ := by
  have htr : ∀ (e : RootPairing.Equiv P P') χ ν,
      P'.toLinearMap (e.weightMap χ) ν = P.toLinearMap χ (e.coweightEquiv ν) := by
    intro e χ ν
    have := LinearMap.congr_fun
      (RootPairing.Hom.weight_coweight_transpose_apply P P' ν e.toHom) χ
    simpa using this
  have hw : ∀ χ, e₁.weightMap χ = e₂.weightMap χ := by
    intro χ
    apply P'.toPerfPair.injective
    ext ν
    change P'.toLinearMap (e₁.weightMap χ) ν = P'.toLinearMap (e₂.weightMap χ) ν
    rw [htr, htr, h]
  have hi : ∀ i, e₁.indexEquiv i = e₂.indexEquiv i := by
    intro i
    apply P'.root.injective
    rw [← RootPairing.Hom.root_weightMap_apply P P' i e₁.toHom,
      ← RootPairing.Hom.root_weightMap_apply P P' i e₂.toHom]
    exact hw (P.root i)
  ext x
  · exact hw x
  · exact h x
  · exact hi x

/-- The coweight map of a composite equivalence is the composite of the coweight maps, in the
opposite order. -/
theorem coweightEquiv_comp_apply {J'' M'' N'' : Type*} [AddCommGroup M''] [AddCommGroup N'']
    {P : RootDatum J M N} {P' : RootDatum J' M' N'} {P'' : RootDatum J'' M'' N''}
    (g : RootPairing.Equiv P' P'') (f : RootPairing.Equiv P P') (ν : N'') :
    (RootPairing.Equiv.comp g f).coweightEquiv ν = f.coweightEquiv (g.coweightEquiv ν) :=
  rfl

end RootData

section Matrix

variable {n : ℕ} {X X' : Type*} [AddCommGroup X] [AddCommGroup X']

/-- The inverse of a matrix normalizing `j` through `φ` normalizes `j` through `φ⁻¹`. -/
theorem normalizing_inv (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) {u : ComplexGL n}
    {φ : X ≃+ X}
    (huj : ∀ z, u * j z * u⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative φ.toAddMonoidHom)))
    (z : Multiplicative X →* ℂˣ) :
    u⁻¹ * j z * u⁻¹⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative φ.symm.toAddMonoidHom)) := by
  have hz : (z.comp (AddMonoidHom.toMultiplicative φ.symm.toAddMonoidHom)).comp
      (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) = z := by
    refine MonoidHom.ext fun y => ?_
    show z (ofAdd (φ.symm (φ (toAdd y)))) = z y
    rw [AddEquiv.symm_apply_apply]
    rfl
  have h := huj (z.comp (AddMonoidHom.toMultiplicative φ.symm.toAddMonoidHom))
  rw [hz] at h
  rw [← h]
  group

/-- Products of normalizing matrices normalize through the composite lattice map. -/
theorem normalizing_mul (j : (Multiplicative X →* ℂˣ) →* ComplexGL n) {u v : ComplexGL n}
    {φ ψ : X ≃+ X}
    (hu : ∀ z, u * j z * u⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative φ.toAddMonoidHom)))
    (hv : ∀ z, v * j z * v⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative ψ.toAddMonoidHom)))
    (z : Multiplicative X →* ℂˣ) :
    u * v * j z * (u * v)⁻¹ =
      j (z.comp (AddMonoidHom.toMultiplicative (φ.trans ψ).toAddMonoidHom)) := by
  have e : u * v * j z * (u * v)⁻¹ = u * (v * j z * v⁻¹) * u⁻¹ := by group
  rw [e, hv, hu]
  exact congrArg j (MonoidHom.ext fun y => rfl)

/-- If `A` conjugates `j` into `j'` along `ℓ` and `u` normalizes `j` through `φ`, then
`A u A⁻¹` normalizes `j'` through `ℓ φ ℓ⁻¹`. -/
theorem conj_normalizing_apply (j : (Multiplicative X →* ℂˣ) →* ComplexGL n)
    (j' : (Multiplicative X' →* ℂˣ) →* ComplexGL n) (A : ComplexGL n) (ℓ : X ≃+ X')
    (hℓ : ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ = j' z')
    (φ : X ≃+ X) {u : ComplexGL n}
    (huj : ∀ z, u * j z * u⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative φ.toAddMonoidHom)))
    (z' : Multiplicative X' →* ℂˣ) :
    A * u * A⁻¹ * j' z' * (A * u * A⁻¹)⁻¹ =
      j' (z'.comp (AddMonoidHom.toMultiplicative ((ℓ.symm.trans φ).trans ℓ).toAddMonoidHom)) := by
  rw [← hℓ z', ← hℓ]
  have hz : (z'.comp (AddMonoidHom.toMultiplicative ((ℓ.symm.trans φ).trans ℓ).toAddMonoidHom)).comp
      (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom) =
      (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)).comp
        (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) := by
    ext x
    simp
  rw [hz, ← huj]
  group

end Matrix

section DualModel

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {G' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G'.X.hom] [LocallyOfFiniteType G'.X.hom]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The coweight map of the Galois action of `σ` is the cocharacter Galois representation of
`σ⁻¹`. -/
theorem galoisAction_coweightEquiv_apply (d : GaloisPinningData F K G) (σ : Γ)
    (ν : cocharacterLattice d.toSplitPinning.torus) :
    (d.galoisAction σ).coweightEquiv ν =
      cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹ ν :=
  LinearMap.congr_fun (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_coweightMap F K
    d.inclusion d.isSplitTorus d.isMaximalTorus.2.1 d.isRootDatum σ) ν

/-- The coweight maps of the Galois actions of `σ` and `σ⁻¹` are mutually inverse. -/
theorem galoisAction_coweightEquiv_inv (d : GaloisPinningData F K G) (σ : Γ)
    (m : cocharacterLattice d.toSplitPinning.torus) :
    (d.galoisAction σ).coweightEquiv ((d.galoisAction σ⁻¹).coweightEquiv m) = m :=
  calc (d.galoisAction σ).coweightEquiv ((d.galoisAction σ⁻¹).coweightEquiv m)
      = cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹
          (cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹⁻¹ m) :=
        (galoisAction_coweightEquiv_apply d σ _).trans
          (congrArg _ (galoisAction_coweightEquiv_apply d σ⁻¹ m))
    _ = m := Representation.self_inv_apply _ σ⁻¹ m

/-- The coweight maps of the Galois actions of `σ⁻¹` and `σ` are mutually inverse. -/
theorem galoisAction_coweightEquiv_inv' (d : GaloisPinningData F K G) (σ : Γ)
    (m : cocharacterLattice d.toSplitPinning.torus) :
    (d.galoisAction σ⁻¹).coweightEquiv ((d.galoisAction σ).coweightEquiv m) = m :=
  calc (d.galoisAction σ⁻¹).coweightEquiv ((d.galoisAction σ).coweightEquiv m)
      = cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹⁻¹
          (cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹ m) :=
        (galoisAction_coweightEquiv_apply d σ⁻¹ _).trans
          (congrArg _ (galoisAction_coweightEquiv_apply d σ m))
    _ = m := Representation.inv_self_apply _ σ⁻¹ m

/-- Composing a character with the cocharacter Galois representation of `σ⁻¹` is composing it
with the coweight map of the Galois action of `σ`. -/
theorem comp_galoisRepresentation_eq (d : GaloisPinningData F K G) (σ : Γ)
    (z : Multiplicative (cocharacterLattice d.toSplitPinning.torus) →* ℂˣ) :
    z.comp (AddMonoidHom.toMultiplicative
      (cocharacterLattice.galoisRepresentation F K d.torus σ⁻¹).toAddMonoidHom) =
    z.comp (AddMonoidHom.toMultiplicative
      (d.galoisAction σ).coweightEquiv.toAddEquiv.toAddMonoidHom) := by
  refine MonoidHom.ext fun y => ?_
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply,
    LinearEquiv.coe_toAddEquiv]
  exact congrArg (fun t => z (ofAdd t)) (galoisAction_coweightEquiv_apply d σ (toAdd y)).symm

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType G'.X.hom] in
/-- Let `A` conjugate the dual torus of a dual model of `G` at a Galois pinning `d` onto the dual
torus of a dual model of `G'` at a Galois pinning `d'` along `ℓ`, and let `f` be an equivalence
of the root data with coweight map `ℓ⁻¹`. Let `θ`, `θ'` be automorphisms of the two root data, with
`θ₁` inverse to `θ` and `θ'₁` inverse to `θ'` on coweights, such that `θ₁` and `θ'₁` are induced
by matrices `g` and `g'` normalizing the dual tori, with `g'⁻¹ (A g A⁻¹)` in the target dual
group. Then `f` intertwines `θ` and `θ'` up to the Weyl group of the target. -/
theorem exists_weyl_comp_of_normalizing (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion) {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩) (A : ComplexGL n)
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z')
    (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum)
    (hf : ∀ ν', f.coweightEquiv ν' = ℓ.symm ν')
    (θ θ₁ : d.toSplitPinning.rootDatum.Aut) (θ' θ'₁ : d'.toSplitPinning.rootDatum.Aut)
    (hθ : ∀ m, θ₁.coweightEquiv (θ.coweightEquiv m) = m)
    (hθ' : ∀ m, θ'.coweightEquiv (θ'₁.coweightEquiv m) = m) {g g' : ComplexGL n}
    (hgj : ∀ z, g * M.embed (choiceOfTorus hG d.torus d.inclusion hd) z * g⁻¹ =
      M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z.comp (AddMonoidHom.toMultiplicative θ₁.coweightEquiv.toAddEquiv.toAddMonoidHom)))
    (hg'j : ∀ z, g' * M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z * g'⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd')
        (z.comp (AddMonoidHom.toMultiplicative θ'₁.coweightEquiv.toAddEquiv.toAddMonoidHom)))
    (hu : g'⁻¹ * (A * g * A⁻¹) ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual) :
    ∃ w ∈ d'.toSplitPinning.rootDatum.weylGroup,
      RootPairing.Equiv.comp f θ = RootPairing.Equiv.comp (w * θ') f := by
  let φ := θ₁.coweightEquiv.toAddEquiv
  let ρ := θ'₁.coweightEquiv.toAddEquiv
  have hnorm := normalizing_mul _ (normalizing_inv _ hg'j)
    (conj_normalizing_apply _ _ A ℓ hℓ φ hgj)
  obtain ⟨w, hw, hwν⟩ := exists_weyl_of_dual_conj hG' d' hd' M' _ hu hnorm
  refine ⟨w, hw, equiv_eq_of_coweightEquiv _ _ fun ν => ?_⟩
  have h1 : ∀ m, φ.symm m = θ.coweightEquiv m := fun m => by
    rw [AddEquiv.symm_apply_eq]
    exact (hθ m).symm
  have h2 : w.coweightEquiv ν = θ'₁.coweightEquiv (ℓ (φ.symm (ℓ.symm ν))) := hwν ν
  simp only [coweightEquiv_comp_apply, RootPairing.Equiv.mul_eq_comp]
  calc θ.coweightEquiv (f.coweightEquiv ν)
      = θ.coweightEquiv (ℓ.symm ν) := congrArg _ (hf ν)
    _ = φ.symm (ℓ.symm ν) := (h1 _).symm
    _ = ℓ.symm (ℓ (φ.symm (ℓ.symm ν))) := (ℓ.symm_apply_apply _).symm
    _ = ℓ.symm (θ'.coweightEquiv (θ'₁.coweightEquiv (ℓ (φ.symm (ℓ.symm ν))))) :=
        congrArg ℓ.symm (hθ' _).symm
    _ = ℓ.symm (θ'.coweightEquiv (w.coweightEquiv ν)) :=
        congrArg (fun x => ℓ.symm (θ'.coweightEquiv x)) h2.symm
    _ = f.coweightEquiv (θ'.coweightEquiv (w.coweightEquiv ν)) := (hf _).symm

/-- Let `A` conjugate the dual torus of a dual model of `G` at a Galois pinning `d` onto the dual
torus of a dual model of `G'` at a Galois pinning `d'` along `ℓ`, and the L-group of the first
into that of the second. An equivalence `f` of the root data with coweight map `ℓ⁻¹` intertwines
the Galois actions up to the Weyl group of the target. -/
theorem exists_weyl_comp_galoisAction (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion) {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩) (A : ComplexGL n)
    (hAσ : ∀ g σ, (g, σ) ∈ 𝒢 → (A * g * A⁻¹, σ) ∈ 𝒢')
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z')
    (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum)
    (hf : ∀ ν', f.coweightEquiv ν' = ℓ.symm ν') (σ : Γ) :
    ∃ w ∈ d'.toSplitPinning.rootDatum.weylGroup,
      RootPairing.Equiv.comp f (d.galoisAction σ) =
        RootPairing.Equiv.comp (w * d'.galoisAction σ) f := by
  obtain ⟨g, hgσ, hgj⟩ := (M.isDual (choiceOfTorus hG d.torus d.inclusion hd)).2.2.2.2.2 σ⁻¹
  obtain ⟨g', hg'σ, hg'j⟩ :=
    (M'.isDual (choiceOfTorus hG' d'.torus d'.inclusion hd')).2.2.2.2.2 σ⁻¹
  have hu : g'⁻¹ * (A * g * A⁻¹) ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual := by
    have h1 := 𝒢'.mul_mem (𝒢'.inv_mem hg'σ) (hAσ g σ⁻¹ hgσ)
    have e : ((g', σ⁻¹)⁻¹ * (A * g * A⁻¹, σ⁻¹) : ComplexGL n × Γ) =
        (g'⁻¹ * (A * g * A⁻¹), 1) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e] at h1
    exact Subgroup.mem_comap.2 h1
  refine exists_weyl_comp_of_normalizing hG d hd hG' d' hd' M M' A ℓ hℓ f hf
    (d.galoisAction σ) (d.galoisAction σ⁻¹) (d'.galoisAction σ) (d'.galoisAction σ⁻¹)
    (galoisAction_coweightEquiv_inv' d σ) (galoisAction_coweightEquiv_inv d' σ)
    (fun z => ?_) (fun z => ?_) hu
  · rw [hgj z]
    exact congrArg _ (comp_galoisRepresentation_eq d σ⁻¹ z)
  · rw [hg'j z]
    exact congrArg _ (comp_galoisRepresentation_eq d' σ⁻¹ z)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType G'.X.hom] in
/-- Composing the conjugating matrix with an element of the target dual group realizing a Weyl
element `w` composes the lattice isomorphism with the coweight map of `w⁻¹`. -/
theorem exists_dual_comp_weyl (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion) {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩) (A : ComplexGL n)
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z')
    {w : d'.toSplitPinning.rootDatum.Aut} (hw : w ∈ d'.toSplitPinning.rootDatum.weylGroup) :
    ∃ v ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual, ∀ z', v * A *
        M.embed (choiceOfTorus hG d.torus d.inclusion hd) (z'.comp (AddMonoidHom.toMultiplicative
          (ℓ.trans w.coweightEquiv.symm.toAddEquiv).toAddMonoidHom)) * (v * A)⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z' := by
  obtain ⟨u, hu, huj⟩ := exists_dual_conj_of_weyl hG' d' hd' M' hw
  refine ⟨u⁻¹, inv_mem hu, fun z' => ?_⟩
  have e : z'.comp (AddMonoidHom.toMultiplicative
      (ℓ.trans w.coweightEquiv.symm.toAddEquiv).toAddMonoidHom) =
      (z'.comp (AddMonoidHom.toMultiplicative
        w.coweightEquiv.symm.toAddEquiv.toAddMonoidHom)).comp
        (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom) := MonoidHom.ext fun y => rfl
  have h := hℓ (z'.comp (AddMonoidHom.toMultiplicative
    w.coweightEquiv.symm.toAddEquiv.toAddMonoidHom))
  rw [← huj] at h
  rw [e]
  calc u⁻¹ * A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
          ((z'.comp (AddMonoidHom.toMultiplicative
            w.coweightEquiv.symm.toAddEquiv.toAddMonoidHom)).comp
            (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * (u⁻¹ * A)⁻¹
      = u⁻¹ * (A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
          ((z'.comp (AddMonoidHom.toMultiplicative
            w.coweightEquiv.symm.toAddEquiv.toAddMonoidHom)).comp
            (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹) * u := by group
    _ = u⁻¹ * (u * M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z' * u⁻¹) * u :=
        congrArg (fun t => u⁻¹ * t * u) h
    _ = M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z' := by group

/-- A matrix conjugation of dual models of groups with based Galois pinnings `d` and `d'`
induces, after multiplication by an element of the target dual group, a lattice isomorphism `ℓ₁`
that is the inverse coweight map of an equivalence of root data matching the bases and
intertwining the Galois actions. -/
theorem exists_based_equivariant (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hθ : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion)
    (hθ' : ∀ σ, d'.galoisAction σ ∈ d'.toSplitPinning.basedRootDatumAut)
    {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩) (A : ComplexGL n)
    (hA : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ↔
      A * g * A⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (hAσ : ∀ g σ, (g, σ) ∈ 𝒢 → (A * g * A⁻¹, σ) ∈ 𝒢')
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z') :
    ∃ v ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual,
      ∃ (ℓ₁ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
        (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
        (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum),
      (∀ z', v * A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
          (z'.comp (AddMonoidHom.toMultiplicative ℓ₁.toAddMonoidHom)) * (v * A)⁻¹ =
        M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z') ∧
      (∀ ν', f.coweightEquiv ν' = ℓ₁.symm ν') ∧
      (∀ i, i ∈ d.toSplitPinning.base.support ↔
        f.indexEquiv i ∈ d'.toSplitPinning.base.support) ∧
      ∀ σ, RootPairing.Equiv.comp f (d.galoisAction σ) =
        RootPairing.Equiv.comp (d'.galoisAction σ) f := by
  obtain ⟨f₀, hf₀⟩ := exists_rootPairingEquiv_of_conj hG d hd hG' d' hd' M M' A hA ℓ hℓ
  obtain ⟨w, hw, hbase⟩ := exists_weyl_comp_based d.toSplitPinning d'.toSplitPinning f₀
  obtain ⟨v, hv, hvj⟩ := exists_dual_comp_weyl hG d hd hG' d' hd' M M' A ℓ hℓ hw
  have hf : ∀ ν', (RootPairing.Equiv.comp w f₀).coweightEquiv ν' =
      (ℓ.trans w.coweightEquiv.symm.toAddEquiv).symm ν' := fun ν' =>
    (coweightEquiv_comp_apply w f₀ ν').trans (hf₀ _)
  refine ⟨v, hv, _, RootPairing.Equiv.comp w f₀, hvj, hf, hbase, fun σ => ?_⟩
  have hAσ' : ∀ g σ, (g, σ) ∈ 𝒢 → (v * A * g * (v * A)⁻¹, σ) ∈ 𝒢' := fun g σ hg => by
    have hv1 : ((v, 1) : ComplexGL n × Γ) ∈ 𝒢' := hv
    have h1 := 𝒢'.mul_mem (𝒢'.mul_mem hv1 (hAσ g σ hg)) (𝒢'.inv_mem hv1)
    convert h1 using 1
    refine Prod.ext ?_ ?_ <;> simp [mul_assoc]
  obtain ⟨w', hw', h⟩ := exists_weyl_comp_galoisAction hG d hd hG' d' hd' M M' (v * A) hAσ' _
    hvj _ hf σ
  exact comp_eq_comp_of_weyl d.toSplitPinning d'.toSplitPinning _ hbase (hθ σ) (hθ' σ) hw' h

end DualModel

end Langlands.Stabilization.Elliptic.DualRealization
