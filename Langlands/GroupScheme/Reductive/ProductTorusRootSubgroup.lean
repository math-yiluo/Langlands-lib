import Langlands.GroupScheme.Reductive.NormalCentralizer
import Langlands.GroupScheme.Reductive.RootPairNoncommutation
import Langlands.GroupScheme.Torus.InducedProducts

/-! # Root subgroups for a product of two tori -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot

section Decomposition

variable {B : Scheme.{u}} {S S₁ S₂ : CommGroupScheme B} {G : GroupScheme B}

/-- If the identity of `S` is `π₁ ≫ e₁ + π₂ ≫ e₂`, a point of the root subgroup of
`e₁ ≫ i` for `a` that commutes with the image of `e₂ ≫ i` lies in the root subgroup of
`i` for `π₁ ≫ a`, with the same affine-line extension. -/
theorem mem_subgroup_of_decomposition (i : S.toGrp ⟶ G)
    (e₁ : S₁ ⟶ S) (π₁ : S ⟶ S₁) (e₂ : S₂ ⟶ S) (π₂ : S ⟶ S₂)
    (hdec : π₁ ≫ e₁ + π₂ ≫ e₂ = 𝟙 S) (a : characterLattice S₁)
    {T : Over B} {g : T ⟶ G.X}
    (hg : g ∈ (subgroup (CommGroupScheme.groupHom e₁ ≫ i) a).carrier T)
    (hfix : g ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom e₂ ≫ i)).fixedSubgroup.carrier T) :
    g ∈ (subgroup i (π₁ ≫ a)).carrier T := by
  obtain ⟨v, hv, hv0⟩ := hg
  refine ⟨v, ?_, hv0⟩
  let w : T ⊗ S.X ⟶ S.X := snd T S.X
  let w₁ : T ⊗ S.X ⟶ S.X := w ≫ (CommGroupScheme.groupHom (π₁ ≫ e₁)).hom.hom
  let w₂ : T ⊗ S.X ⟶ S.X := w ≫ (CommGroupScheme.groupHom (π₂ ≫ e₂)).hom.hom
  have hw : w = w₁ * w₂ := by
    have h := comp_groupHom_add w (π₁ ≫ e₁) (π₂ ≫ e₂)
    rw [hdec] at h
    calc w = w ≫ (CommGroupScheme.groupHom (𝟙 S)).hom.hom := rfl
      _ = w₁ * w₂ := h
  have hcomm : Commute (w₂ ≫ i.hom.hom) (fst T S.X ≫ g) := by
    have h := (mem_conjugation_fixedSubgroup_iff _ g).mp hfix (T ⊗ S.X) (fst T S.X)
      (w ≫ (CommGroupScheme.groupHom π₂).hom.hom)
    show Commute (w ≫ (CommGroupScheme.groupHom (π₂ ≫ e₂)).hom.hom ≫ i.hom.hom)
      (fst T S.X ≫ g)
    rw [← Category.assoc, comp_groupHom_comp, Category.assoc, Category.assoc]
    simpa only [CommGroupScheme.groupHom, Grp.comp_hom_hom, Category.assoc] using h
  have horbit : orbit i g = (T ◁ (CommGroupScheme.groupHom π₁).hom.hom) ≫
      orbit (CommGroupScheme.groupHom e₁ ≫ i) g := by
    simp only [orbit, AutomorphicAction.conjugation_act, MonObj.comp_mul, GrpObj.comp_inv,
      whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
    change (w ≫ i.hom.hom) * (fst T S.X ≫ g) * (w ≫ i.hom.hom)⁻¹ =
      (w₁ ≫ i.hom.hom) * (fst T S.X ≫ g) * (w₁ ≫ i.hom.hom)⁻¹
    rw [hw, MonObj.mul_comp, mul_inv_rev]
    calc (w₁ ≫ i.hom.hom) * (w₂ ≫ i.hom.hom) * (fst T S.X ≫ g) *
          ((w₂ ≫ i.hom.hom)⁻¹ * (w₁ ≫ i.hom.hom)⁻¹)
        = (w₁ ≫ i.hom.hom) * ((w₂ ≫ i.hom.hom) * (fst T S.X ≫ g)) *
          (w₂ ≫ i.hom.hom)⁻¹ * (w₁ ≫ i.hom.hom)⁻¹ := by group
      _ = (w₁ ≫ i.hom.hom) * ((fst T S.X ≫ g) * (w₂ ≫ i.hom.hom)) *
          (w₂ ≫ i.hom.hom)⁻¹ * (w₁ ≫ i.hom.hom)⁻¹ := by rw [hcomm.eq]
      _ = _ := by group
  have hchar : T ◁ ((CommGroupScheme.groupHom (π₁ ≫ a)).hom.hom ≫
        AffineLine.unitInclusion B) =
      (T ◁ (CommGroupScheme.groupHom π₁).hom.hom) ≫
        T ◁ ((CommGroupScheme.groupHom a).hom.hom ≫ AffineLine.unitInclusion B) := by
    rw [← whiskerLeft_comp]
    rfl
  rw [IsOrbitExtension] at hv ⊢
  rw [hchar, Category.assoc, hv, horbit]

end Decomposition

section Product

variable {B : Scheme.{u}} {S₁ S₂ : CommGroupScheme B} {G : GroupScheme B}

/-- A point of the root subgroup of the first factor that commutes with the second factor
lies in the root subgroup of the product torus for the character through the first
projection. -/
theorem mem_subgroup_prodFst (i : (CommGroupScheme.prod S₁ S₂).toGrp ⟶ G)
    (a : characterLattice S₁) {T : Over B} {g : T ⟶ G.X}
    (hg : g ∈ (subgroup (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ i)
      a).carrier T)
    (hfix : g ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ i)).fixedSubgroup.carrier T) :
    g ∈ (subgroup i (CommGroupScheme.prodFst S₁ S₂ ≫ a)).carrier T :=
  mem_subgroup_of_decomposition i _ _ _ (CommGroupScheme.prodSnd S₁ S₂)
    (CommGroupScheme.prod_decomposition S₁ S₂) a hg hfix

/-- A point of the root subgroup of the second factor that commutes with the first factor
lies in the root subgroup of the product torus for the character through the second
projection. -/
theorem mem_subgroup_prodSnd (i : (CommGroupScheme.prod S₁ S₂).toGrp ⟶ G)
    (a : characterLattice S₂) {T : Over B} {g : T ⟶ G.X}
    (hg : g ∈ (subgroup (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ i)
      a).carrier T)
    (hfix : g ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ i)).fixedSubgroup.carrier T) :
    g ∈ (subgroup i (CommGroupScheme.prodSnd S₁ S₂ ≫ a)).carrier T :=
  mem_subgroup_of_decomposition i _ _ _ (CommGroupScheme.prodFst S₁ S₂)
    (by rw [add_comm]; exact CommGroupScheme.prod_decomposition S₁ S₂) a hg hfix

end Product

section Commutation

variable {k : Type u} [Field k] {S₁ S₂ : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- The character lattice of a split torus has no torsion. -/
theorem eq_zero_of_nsmul_eq_zero {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} {n : ℕ} (hn : 0 < n)
    (h : n • a = 0) : a = 0 := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hS
  let eC : S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let := latticePairing_isPerfPair_of_split eC
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing S)).injective
  ext ν
  have h' := congrArg (fun χ => latticePairing S χ ν) h
  simp only [map_nsmul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply,
    nsmul_eq_mul] at h'
  simpa [hn.ne'] using h'

/-- A character of a split torus vanishes when it pairs to zero with a spanning set of
cocharacters. -/
theorem eq_zero_of_latticePairing_eq_zero {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} {s : Set (cocharacterLattice S)}
    (hs : Submodule.span ℤ s = ⊤) (h : ∀ ν ∈ s, latticePairing S a ν = 0) : a = 0 := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hS
  let eC : S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let := latticePairing_isPerfPair_of_split eC
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing S)).injective
  rw [map_zero]
  exact LinearMap.ext_on hs (fun ν hν => h ν hν)

/-- Let `i` be a homomorphism from a product of two split tori. A point of the root
subgroup of the first factor for `a` commuting with the second factor, and a point of the
root subgroup of the second factor for `b` commuting with the first factor, commute when no
strictly positive combination of the two characters through the projections is a root of
`i`. -/
theorem commute_of_prod_no_strict_combinations (hS₁ : IsSplitTorus S₁.toGrp)
    (hS₂ : IsSplitTorus S₂.toGrp) (i : (CommGroupScheme.prod S₁ S₂).toGrp ⟶ G)
    (a : characterLattice S₁) (b : characterLattice S₂) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ n m : ℕ, 0 < n → 0 < m →
      n • (CommGroupScheme.prodFst S₁ S₂ ≫ a) + m • (CommGroupScheme.prodSnd S₁ S₂ ≫ b) ∉
        roots i)
    {T : Over (Spec (CommRingCat.of k))} {x y : T ⟶ G.X}
    (hx : x ∈ (subgroup (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ i)
      a).carrier T)
    (hxfix : x ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ i)).fixedSubgroup.carrier T)
    (hy : y ∈ (subgroup (CommGroupScheme.groupHom (CommGroupScheme.prodInr S₁ S₂) ≫ i)
      b).carrier T)
    (hyfix : y ∈ (AutomorphicAction.conjugation
      (CommGroupScheme.groupHom (CommGroupScheme.prodInl S₁ S₂) ≫ i)).fixedSubgroup.carrier T) :
    Commute x y := by
  have hfst : CommGroupScheme.prodFst S₁ S₂ ≫ a ≠ 0 := by
    intro h
    apply ha
    have h' := congrArg (fun f => CommGroupScheme.prodInl S₁ S₂ ≫ f) h
    simpa only [← Category.assoc, CommGroupScheme.prodInl_fst, Category.id_comp,
      Limits.comp_zero] using h'
  have hsnd : CommGroupScheme.prodSnd S₁ S₂ ≫ b ≠ 0 := by
    intro h
    apply hb
    have h' := congrArg (fun f => CommGroupScheme.prodInr S₁ S₂ ≫ f) h
    simpa only [← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp,
      Limits.comp_zero] using h'
  have hne : ∀ n m : ℕ, 0 < n → 0 < m →
      n • (CommGroupScheme.prodFst S₁ S₂ ≫ a) + m • (CommGroupScheme.prodSnd S₁ S₂ ≫ b) ≠ 0 := by
    intro n m hn _ h0
    apply ha
    have h' := congrArg (fun f => CommGroupScheme.prodInl S₁ S₂ ≫ f) h0
    simp only [Preadditive.comp_add, Preadditive.comp_nsmul, ← Category.assoc,
      CommGroupScheme.prodInl_fst, CommGroupScheme.prodInl_snd, Category.id_comp,
      Limits.zero_comp, nsmul_zero, add_zero, Limits.comp_zero] at h'
    exact eq_zero_of_nsmul_eq_zero hS₁ hn h'
  exact RootPairNoncommutation.commute_of_no_strict_combinations (hS₁.tensor hS₂) i _ _
    hfst hsnd (fun n m hn hm => ⟨hne n m hn hm, hab n m hn hm⟩)
    (mem_subgroup_prodFst i a hx hxfix) (mem_subgroup_prodSnd i b hy hyfix)

end Commutation

end Langlands.GroupScheme.RelativeRoot
