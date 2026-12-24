import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.RootDatumEquiv
import Langlands.Stabilization.Elliptic.DualModel.Compare
import Langlands.GroupScheme.Reductive.TitsIndexIndependenceProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Coroots and Weyl groups transported along a matrix conjugation of dual models -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.DualRealization

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Coroots

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- Two root data of the same split maximal torus have the same coroots. -/
theorem range_coroot_eq (p : SplitPinning G) {J : Type*}
    {Q : RootDatum J (characterLattice p.torus) (cocharacterLattice p.torus)}
    (hQ : IsRootDatumOf p.inclusion Q) :
    Set.range Q.coroot = Set.range p.rootDatum.coroot := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have := p.isConnectedReductive.smooth
  let : Finite (weylImage p.inclusion) :=
    splitTorusWeylImageFinite k G p.torus p.isSplitTorus p.inclusion p.isMaximalTorus.2.1
  have hpair : p.rootDatum.toLinearMap = Q.toLinearMap := p.isRootDatum.1.trans hQ.1.symm
  have hroots : Set.range p.rootDatum.root = Set.range Q.root :=
    p.isRootDatum.2.1.trans hQ.2.1.symm
  have horder : ∀ i j, IsOfFinOrder (p.rootDatum.reflection i * Q.reflection j) := by
    intro i j
    have hi : RootPairing.Equiv.weightHom p.rootDatum
        (RootPairing.Equiv.reflection p.rootDatum i) ∈ weylImage p.inclusion :=
      p.isRootDatum.abstractWeylImage_le
        ⟨_, RootPairing.reflection_mem_weylGroup p.rootDatum i, rfl⟩
    have hj : RootPairing.Equiv.weightHom Q (RootPairing.Equiv.reflection Q j) ∈
        weylImage p.inclusion :=
      hQ.abstractWeylImage_le ⟨_, RootPairing.reflection_mem_weylGroup Q j, rfl⟩
    have h := (weylImage p.inclusion).subtype.isOfFinOrder
      (isOfFinOrder_of_finite (⟨_, (weylImage p.inclusion).mul_mem hi hj⟩ :
        weylImage p.inclusion))
    simpa using h
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ : Q.root j ∈ Set.range p.rootDatum.root := hroots ▸ ⟨j, rfl⟩
    exact ⟨i, Langlands.LinearAlgebra.coroot_eq_of_isOfFinOrder_mul p.rootDatum Q hpair hi
      (horder i j)⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ : p.rootDatum.root i ∈ Set.range Q.root := hroots ▸ ⟨i, rfl⟩
    exact ⟨j, (Langlands.LinearAlgebra.coroot_eq_of_isOfFinOrder_mul p.rootDatum Q hpair
      hj.symm (horder i j)).symm⟩

/-- An isomorphism of the cocharacter lattices of two split tori is induced by an isomorphism
of the tori. -/
theorem exists_iso_of_cocharacterEquiv {A C : CommGroupScheme (Spec (CommRingCat.of k))}
    (hA : IsSplitTorus A.toGrp) (hC : IsSplitTorus C.toGrp)
    (f : cocharacterLattice A ≃+ cocharacterLattice C) :
    ∃ e : A ≅ C, ∀ ν, ν ≫ e.hom = f ν := by
  obtain ⟨h, hh⟩ := hA.exists_hom_of_cocharacterMap f.toIntLinearEquiv.toLinearMap
  obtain ⟨h', hh'⟩ := hC.exists_hom_of_cocharacterMap f.symm.toIntLinearEquiv.toLinearMap
  refine ⟨⟨h, h', ?_, ?_⟩, fun ν => hh ν⟩
  · apply hA.hom_ext_of_cocharacters_over_field
    intro ν
    rw [← Category.assoc, hh, hh', Category.comp_id]
    simp
  · apply hC.hom_ext_of_cocharacters_over_field
    intro ν
    rw [← Category.assoc, hh', hh, Category.comp_id]
    simp

end Coroots

section Matrix

/-- If `A` conjugates `j` into `j'` along `ℓ` and `u` normalizes `j` through the lattice
automorphism `φ`, then `A u A⁻¹` normalizes `j'` through `ℓ φ ℓ⁻¹`. -/
theorem conj_normalizing {n : ℕ} {X X' : Type*} [AddCommGroup X] [AddCommGroup X']
    {D D' : Subgroup (ComplexGL n)} (j : (Multiplicative X →* ℂˣ) →* ComplexGL n)
    (j' : (Multiplicative X' →* ℂˣ) →* ComplexGL n) (A : ComplexGL n)
    (hA : ∀ g ∈ D, A * g * A⁻¹ ∈ D') (ℓ : X ≃+ X')
    (hℓ : ∀ z', A * j (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ = j' z')
    (φ : X ≃+ X) {u : ComplexGL n} (hu : u ∈ D)
    (huj : ∀ z, u * j z * u⁻¹ = j (z.comp (AddMonoidHom.toMultiplicative φ.toAddMonoidHom))) :
    ∃ u' ∈ D', ∀ z', u' * j' z' * u'⁻¹ =
      j' (z'.comp (AddMonoidHom.toMultiplicative ((ℓ.symm.trans φ).trans ℓ).toAddMonoidHom)) := by
  refine ⟨A * u * A⁻¹, hA u hu, fun z' => ?_⟩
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

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The coroots of the root datum of a Galois pinning are the weights of the root subgroups
of a dual model at the corresponding torus. -/
theorem coroots_eq (hG : IsConnectedReductive G) (d : GaloisPinningData F K G)
    (hd : IsMaximalTorus d.inclusion) {L : MatrixLGroup Γ} (M : DualModel F G L) :
    Set.range d.toSplitPinning.rootDatum.coroot =
      {x | IsDualRoot (choiceOfTorus hG d.torus d.inclusion hd) L
        (M.embed (choiceOfTorus hG d.torus d.inclusion hd)) x} := by
  obtain ⟨h, J, hJ, P, hP, hred, hcor⟩ :=
    (M.isDual (choiceOfTorus hG d.torus d.inclusion hd)).2.2.2.2.1
  rw [← hcor]
  exact (range_coroot_eq d.toSplitPinning hP).symm

/-- A Weyl element of the root datum of a Galois pinning is realized in the dual group of a
dual model, acting on the dual torus through its coweight map. -/
theorem exists_dual_conj_of_weyl (hG : IsConnectedReductive G) (d : GaloisPinningData F K G)
    (hd : IsMaximalTorus d.inclusion) {L : MatrixLGroup Γ} (M : DualModel F G L)
    {w : d.toSplitPinning.rootDatum.Aut} (hw : w ∈ d.toSplitPinning.rootDatum.weylGroup) :
    ∃ u ∈ L.dual, ∀ z, u * M.embed (choiceOfTorus hG d.torus d.inclusion hd) z * u⁻¹ =
      M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z.comp (AddMonoidHom.toMultiplicative w.coweightEquiv.symm.toAddEquiv.toAddMonoidHom)) := by
  let p := d.toSplitPinning
  obtain ⟨g', φ', hg', hw'⟩ := TitsIndexIndependence.exists_conj_comp_weyl p p
    (g := 1) (φ := Iso.refl _) (by exact IsNormalizingPoint.one) (RootPairing.Equiv.id _)
    (fun χ => by simp) hw
  have hwχ : ∀ χ, w.weightMap χ = φ'.inv ≫ χ := fun χ => by
    simpa [RootPairing.Equiv.id_comp] using hw' χ
  have hν := (DualModelConstruction.weightMap_iff_coweightMap p.isRootDatum.1 p.isRootDatum.1
    w φ').1 hwχ
  have key : ∀ ν, w.coweightEquiv.symm ν = ν ≫ φ'.hom := fun ν => by
    rw [LinearEquiv.symm_apply_eq, hν, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨u, hu, huj⟩ := (M.compare (choiceOfTorus hG d.torus d.inclusion hd)
    (choiceOfTorus hG d.torus d.inclusion hd) φ').1 ⟨g', hg'⟩
  refine ⟨u, hu, fun z => ?_⟩
  rw [huj]
  congr 1
  refine MonoidHom.ext fun x => ?_
  show z (ofAdd (toAdd x ≫ φ'.hom)) = z (ofAdd (w.coweightEquiv.symm (toAdd x)))
  exact congrArg (fun y => z (ofAdd y)) (key (toAdd x)).symm

/-- An element of the dual group of a dual model normalizing the dual torus through a lattice
automorphism `ψ` gives a Weyl element of the root datum of the pinning with coweight map
`ψ⁻¹`. -/
theorem exists_weyl_of_dual_conj (hG : IsConnectedReductive G) (d : GaloisPinningData F K G)
    (hd : IsMaximalTorus d.inclusion) {L : MatrixLGroup Γ} (M : DualModel F G L)
    (ψ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG d.torus d.inclusion hd).lattice K)
    {u : ComplexGL L.n} (hu : u ∈ L.dual)
    (huj : ∀ z, u * M.embed (choiceOfTorus hG d.torus d.inclusion hd) z * u⁻¹ =
      M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z.comp (AddMonoidHom.toMultiplicative ψ.toAddMonoidHom))) :
    ∃ w ∈ d.toSplitPinning.rootDatum.weylGroup, ∀ ν, w.coweightEquiv ν = ψ.symm ν := by
  let p := d.toSplitPinning
  obtain ⟨e, he⟩ := exists_iso_of_cocharacterEquiv
    (A := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.torus)
    (C := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.torus)
    d.isSplitTorus d.isSplitTorus ψ
  have key : ∀ ν : cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj d.torus),
      ψ.symm ν = ν ≫ e.inv := fun ν => by
    rw [AddEquiv.symm_apply_eq]
    have h := he (ν ≫ e.inv)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    exact h
  obtain ⟨g, hg⟩ := (M.compare (choiceOfTorus hG d.torus d.inclusion hd)
      (choiceOfTorus hG d.torus d.inclusion hd) e).2 ⟨u, hu, fun z => by
    rw [huj]
    congr 1
    refine MonoidHom.ext fun x => ?_
    show z (ofAdd (ψ (toAdd x))) = z (ofAdd (toAdd x ≫ e.hom))
    exact congrArg (fun y => z (ofAdd y)) (he (toAdd x)).symm⟩
  obtain ⟨w, hw, hwχ⟩ := (DualModelConstruction.exists_normalizing_iff p e).1 ⟨g, hg⟩
  have hν := (DualModelConstruction.weightMap_iff_coweightMap p.isRootDatum.1 p.isRootDatum.1
    w e).1 hwχ
  exact ⟨w, hw, fun ν => (hν ν).trans (key ν).symm⟩

variable {G' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G'.X.hom]

/-- A matrix conjugation of dual models that carries the dual torus at a Galois pinning of `G`
onto the dual torus at a Galois pinning of `G'` along a lattice isomorphism `ℓ` is induced by an
equivalence of the two root data, with coweight map `ℓ⁻¹`. -/
theorem exists_rootPairingEquiv_of_conj (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hd : IsMaximalTorus d.inclusion)
    (hG' : IsConnectedReductive G') (d' : GaloisPinningData F K G')
    (hd' : IsMaximalTorus d'.inclusion) {n : ℕ} {𝒢 𝒢' : Subgroup (ComplexGL n × Γ)}
    {c : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢 : Set (ComplexGL n × Γ)))}
    {c' : IsConnected ((fun g => (g, (1 : Γ))) ⁻¹' (𝒢' : Set (ComplexGL n × Γ)))}
    (M : DualModel F G ⟨n, 𝒢, c⟩) (M' : DualModel F G' ⟨n, 𝒢', c'⟩) (A : ComplexGL n)
    (hA : ∀ g, g ∈ (⟨n, 𝒢, c⟩ : MatrixLGroup Γ).dual ↔
      A * g * A⁻¹ ∈ (⟨n, 𝒢', c'⟩ : MatrixLGroup Γ).dual)
    (ℓ : (choiceOfTorus hG d.torus d.inclusion hd).lattice K ≃+
      (choiceOfTorus hG' d'.torus d'.inclusion hd').lattice K)
    (hℓ : ∀ z', A * M.embed (choiceOfTorus hG d.torus d.inclusion hd)
        (z'.comp (AddMonoidHom.toMultiplicative ℓ.toAddMonoidHom)) * A⁻¹ =
      M'.embed (choiceOfTorus hG' d'.torus d'.inclusion hd') z') :
    ∃ f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum,
      ∀ ν', f.coweightEquiv ν' = ℓ.symm ν' := by
  refine (exists_rootPairingEquiv_of_coroot_weyl d.toSplitPinning.rootDatum
    d'.toSplitPinning.rootDatum ℓ.toIntLinearEquiv ?_ ?_).imp fun f hf ν' => hf ν'
  · intro ν
    have h1 := Set.ext_iff.1 (coroots_eq hG d hd M) ν
    have h2 := Set.ext_iff.1 (coroots_eq hG' d' hd' M') (ℓ ν)
    exact h1.trans ((isDualRoot_conj_iff _ _ _ _ A hA ℓ hℓ ν).trans h2.symm)
  · intro i
    obtain ⟨u, hu, huj⟩ := exists_dual_conj_of_weyl hG d hd M
      (RootPairing.reflection_mem_weylGroup _ i)
    obtain ⟨u', hu', hu'j⟩ := conj_normalizing _ _ A (fun g hg => (hA g).1 hg) ℓ hℓ _ hu huj
    obtain ⟨w', hw', hw'ν⟩ := exists_weyl_of_dual_conj hG' d' hd' M' _ hu' hu'j
    refine ⟨w', hw', fun ν => (hw'ν _).trans ?_⟩
    simp [RootPairing.Equiv.reflection_coweightEquiv]
    exact congrArg ℓ (congrArg (RootPairing.coreflection d.toSplitPinning.rootDatum i)
      (ℓ.symm_apply_apply ν))

end DualModel

end Langlands.Stabilization.Elliptic.DualRealization
