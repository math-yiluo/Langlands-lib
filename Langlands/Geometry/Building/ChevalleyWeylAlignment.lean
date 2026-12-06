import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.WeylPerm
import Langlands.GroupScheme.Reductive.RootDatumGaloisSimpleRoots
import Langlands.GroupScheme.Rational.TitsBraidProof
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.GroupScheme.Reductive.RootDatumRationalBase
import Langlands.Geometry.Building.PinnedChevalleyWeylFixing
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Pinned Weyl representatives between stable simple-root bases -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RootPairing
open scoped CategoryTheory.MonObj
open Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building.ChevalleyWeylAlignment

section Bases

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum J X Y}
  [Finite J] [D.IsReduced] (b c : D.Base)

/-- The positive-to-negative count uses the source base for positivity and the target base for
negativity. -/
private def crossedInversions (s : Equiv.Perm J) : Set J :=
  {j | b.IsPos j ∧ ¬ c.IsPos (s j)}

private theorem crossedInversions_decrease {s : Equiv.Perm J} (hs : s ∈ weylPerms b)
    (a : b.support) (ha : ¬ c.IsPos (s a)) :
    (crossedInversions b c (s * simplePerm b a)).ncard < (crossedInversions b c s).ncard := by
  classical
  let I := crossedInversions b c s
  let I' := crossedInversions b c (s * simplePerm b a)
  have hW := isWeylLike_of_mem b hs
  have haI : (a : J) ∈ I := ⟨b.isPos_of_mem_support a.property, ha⟩
  have haI' : (a : J) ∉ I' := by
    change ¬ (b.IsPos a ∧ ¬ c.IsPos (s (D.reflectionPerm a a)))
    rw [hW.map_reflectionPerm_self, isPos_reflectionPerm_self_iff]
    exact fun h => h.2 ha
  have himage : simplePerm b a '' (I \ {(a : J)}) = I' := by
    ext k
    constructor
    · rintro ⟨j, ⟨⟨hjpos, hjneg⟩, hja⟩, rfl⟩
      refine ⟨isPos_simplePerm b hjpos hja, ?_⟩
      simpa [Equiv.Perm.mul_apply, simplePerm, reflectionPerm_self] using hjneg
    · intro hk
      have hka : k ≠ (a : J) := fun h => haI' (h ▸ hk)
      obtain ⟨hkpos, hkneg⟩ := hk
      refine ⟨simplePerm b a k, ⟨⟨isPos_simplePerm b hkpos hka, ?_⟩,
        simplePerm_ne_self_of_isPos b hkpos hka⟩, by simp [simplePerm, reflectionPerm_self]⟩
      exact hkneg
  have hcard : I'.ncard = (I \ {(a : J)}).ncard := by
    rw [← himage, Set.ncard_image_of_injective _ (Equiv.injective _)]
  have hsplit := Set.ncard_sdiff_singleton_add_one (s := I) haI
  change I'.ncard < I.ncard
  omega

omit [D.IsReduced] in
private theorem maps_positive_of_maps_simple {s : Equiv.Perm J} (hs : IsWeylLike s (P := D))
    (h : ∀ a ∈ b.support, c.IsPos (s a)) {j : J} (hj : b.IsPos j) : c.IsPos (s j) := by
  obtain ⟨f, hf⟩ := hs.linear
  apply hj.induction_on_add
  · exact h
  · intro j a l hsum hpos ha
    apply hpos.add (h a ha)
    rw [hf l, hf j, hf a, hsum, map_add]

private theorem maps_positive_iff_of_maps_simple {s : Equiv.Perm J}
    (hs : IsWeylLike s (P := D)) (h : ∀ a ∈ b.support, c.IsPos (s a)) (j : J) :
    c.IsPos (s j) ↔ b.IsPos j := by
  refine ⟨fun hj => ?_, maps_positive_of_maps_simple b c hs h⟩
  by_contra hn
  have hp := maps_positive_of_maps_simple b c hs h ((isPos_reflectionPerm_self_iff b j).mpr hn)
  rw [hs.map_reflectionPerm_self, isPos_reflectionPerm_self_iff] at hp
  exact hp hj

omit [D.IsReduced] in
private theorem maps_simple_iff_of_maps_positive {s : Equiv.Perm J}
    (hs : IsWeylLike s (P := D)) (hs' : IsWeylLike s.symm (P := D))
    (h : ∀ i, c.IsPos (s i) ↔ b.IsPos i) (j : J) :
    s j ∈ c.support ↔ j ∈ b.support := by
  obtain ⟨f, hf⟩ := hs.linear
  obtain ⟨g, hg⟩ := hs'.linear
  rw [c.mem_support_iff_positive_indecomposable D, b.mem_support_iff_positive_indecomposable D,
    h]
  constructor
  · rintro ⟨hj, hind⟩
    refine ⟨hj, fun p q hp hq he => hind (s p) (s q) ((h p).mpr hp) ((h q).mpr hq) ?_⟩
    rw [hf j, hf p, hf q, he, map_add]
  · rintro ⟨hj, hind⟩
    refine ⟨hj, fun p q hp hq he => hind (s.symm p) (s.symm q) ((h _).mp (by simpa using hp))
      ((h _).mp (by simpa using hq)) ?_⟩
    have he' := congrArg g he
    rw [map_add, ← hg, ← hg, ← hg, Equiv.symm_apply_apply] at he'
    exact he'

/-- A Weyl permutation sends the positive system of one base to that of the other. -/
theorem exists_weylPermutation_matching_bases :
    ∃ w : weylPerms b, ∀ j, (w : Equiv.Perm J) j ∈ c.support ↔ j ∈ b.support := by
  classical
  let h : ∃ n : ℕ, ∃ s : weylPerms b, (crossedInversions b c s).ncard = n :=
    ⟨_, 1, rfl⟩
  obtain ⟨w, hw⟩ := Nat.find_spec h
  have hpos : ∀ a ∈ b.support, c.IsPos ((w : Equiv.Perm J) a) := by
    intro a ha
    by_contra hneg
    have hl := crossedInversions_decrease b c w.property ⟨a, ha⟩ hneg
    have hm := Nat.find_min' h
      ⟨w * wsimple b ⟨a, ha⟩, rfl⟩
    change Nat.find h ≤ (crossedInversions b c ((w : Equiv.Perm J) * simplePerm b ⟨a, ha⟩)).ncard at hm
    omega
  have hW := isWeylLike_of_mem b w.property
  have hWi : IsWeylLike (w : Equiv.Perm J).symm (P := D) :=
    isWeylLike_of_mem b ((weylPerms b).inv_mem w.property)
  exact ⟨w, maps_simple_iff_of_maps_positive b c hW hWi
    (maps_positive_iff_of_maps_simple b c hW hpos)⟩

/-- A Weyl permutation preserving the simple support is the identity. -/
theorem weylPermutation_eq_one_of_preserves_base (w : weylPerms b)
    (hw : ∀ j ∈ b.support, (w : Equiv.Perm J) j ∈ b.support) : w = 1 := by
  classical
  have hW := isWeylLike_of_mem b w.property
  have hzero : invCount b (w : Equiv.Perm J) = 0 := by
    unfold invCount
    rw [show {j : J | b.IsPos j ∧ ¬ b.IsPos ((w : Equiv.Perm J) j)} = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun j h => h.2
        (maps_positive_of_maps_simple b b hW (fun a ha => b.isPos_of_mem_support (hw a ha)) h.1),
      Set.ncard_empty]
  obtain ⟨x, hx, hlen⟩ := exists_reduced b w.property
  rw [hzero, List.length_eq_zero_iff] at hlen
  subst x
  exact Subtype.ext hx.symm

/-- Two Weyl permutations carrying one prescribed simple support to another are equal. -/
theorem weylPermutation_eq_of_matching_bases {w z : weylPerms b}
    (hw : ∀ j, (w : Equiv.Perm J) j ∈ c.support ↔ j ∈ b.support)
    (hz : ∀ j, (z : Equiv.Perm J) j ∈ c.support ↔ j ∈ b.support) : w = z := by
  have h := weylPermutation_eq_one_of_preserves_base b (z⁻¹ * w) (fun j hj => by
    apply (hz _).mp
    change (z : Equiv.Perm J) ((z : Equiv.Perm J).symm ((w : Equiv.Perm J) j)) ∈ c.support
    rw [Equiv.apply_symm_apply]
    exact (hw j).mpr hj)
  exact (inv_mul_eq_one.mp h).symm

omit [Finite J] [D.IsReduced] in
private theorem wordPerm_map_basePermutation (s : Equiv.Perm J) (hs : IsWeylLike s (P := D))
    (e : b.support ≃ b.support) (he : ∀ a, (e a : J) = s a) (x : List b.support) :
    wordPerm b (x.map e) = s * wordPerm b x * s⁻¹ := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, wordPerm_cons, wordPerm_cons, ih]
    have heq : simplePerm b (e a) = s * simplePerm b a * s⁻¹ := by
      change D.reflectionPerm (e a : J) = _
      rw [he]
      exact (hs.conj a).symm
    rw [heq]
    group

variable [Module.IsTorsionFree ℤ X]

/-- The reduced-word representative of a Weyl permutation between two stable bases is fixed
by compatible transport of the simple generators. -/
theorem braidSection_fixed_of_preserves_bases {M : Type u} [Group M]
    (t : b.support → M) (hbraid : Langlands.Group.SatisfiesBraidRelations (wsimple b) t)
    {w : weylPerms b} (hw : ∀ j, (w : Equiv.Perm J) j ∈ c.support ↔ j ∈ b.support)
    (s : Equiv.Perm J) (hs : IsWeylLike s (P := D))
    (hb : ∀ j, s j ∈ b.support ↔ j ∈ b.support)
    (hc : ∀ j, s j ∈ c.support ↔ j ∈ c.support)
    (φ : M →* M) (hφ : ∀ a : b.support, φ (t a) = t ⟨s a, (hb a).mpr a.property⟩) :
    φ (braidSection b t w) = braidSection b t w := by
  let e : b.support ≃ b.support := Equiv.subtypeEquiv s (fun j => (hb j).symm)
  let x := reducedWord b w
  let y := x.map e
  let w' : weylPerms b := ⟨wordPerm b y, wordPerm_mem b y⟩
  have he (a : b.support) : (e a : J) = s a := rfl
  have hw' : ∀ j, (w' : Equiv.Perm J) j ∈ c.support ↔ j ∈ b.support := by
    intro j
    change wordPerm b (x.map e) j ∈ c.support ↔ _
    rw [wordPerm_map_basePermutation b s hs e he, wordPerm_reducedWord b w]
    change s ((w : Equiv.Perm J) (s.symm j)) ∈ c.support ↔ j ∈ b.support
    rw [hc, hw, ← hb (s.symm j), Equiv.apply_symm_apply]
  have heq := weylPermutation_eq_of_matching_bases b c hw' hw
  have hy : wordPerm b y = (w : Equiv.Perm J) := congrArg Subtype.val heq
  have hlen : y.length = invCount b (w : Equiv.Perm J) := by
    dsimp only [y]
    rw [List.length_map, length_reducedWord]
  calc
    φ (braidSection b t w) = (y.map t).prod := by
      change φ ((x.map t).prod) = _
      rw [map_list_prod, List.map_map, show φ ∘ t = t ∘ e from funext hφ, ← List.map_map]
    _ = _ := (braidSection_eq b hbraid w y hy hlen).symm

end Bases

/-- The index permutation of a root-datum automorphism transports the roots and conjugates
reflection permutations. -/
theorem isWeylLike_indexEquiv {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {D : RootDatum J X Y} (A : D.Aut) : IsWeylLike A.indexEquiv (P := D) := by
  refine ⟨⟨A.weightMap.toAddMonoidHom, fun i => (A.root_weightMap_apply D D i).symm⟩, ?_⟩
  intro j
  have he := Langlands.GroupScheme.StarActionIndependence.conjAut_reflection A j
  ext k
  have hk := congrArg (fun e : D.Aut => e.indexEquiv k) he
  exact hk

section TitsRepresentatives

open Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence Langlands.GroupScheme.SplitExistence.ChevalleyData

variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] (p : SplitPinning H)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced
private local instance : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
  isTorsionFree_weight p.rootDatum

private def indexPermutation : relativeWeylGroup p.inclusion →* Equiv.Perm p.rootIndex :=
  p.isRootDatum.relativeRootEquiv.symm.permCongrHom.toMonoidHom.comp
    (relativeWeylRootPermutation p.inclusion)

private theorem indexPermutation_injective : Function.Injective (indexPermutation p) :=
  p.isRootDatum.relativeRootEquiv.symm.permCongrHom.injective.comp
    (p.isConnectedReductive.relativeWeylRootPermutation_injective_of_isMaximalTorus
      p.inclusion p.isMaximalTorus p.isSplitTorus)

private theorem indexPermutation_simple (a : p.base.support) :
    indexPermutation p (p.titsWeylProjection (p.titsNormalizerGenerator a)) = simplePerm p.base a := by
  ext j
  apply p.rootDatum.root.injective
  change p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm
    (relativeWeylRootPermutation p.inclusion
      (p.titsWeylProjection (p.titsNormalizerGenerator a)) (p.isRootDatum.relativeRootEquiv j))) = _
  rw [show ∀ β, p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm β) = β.val from
    fun β => congrArg Subtype.val (p.isRootDatum.relativeRootEquiv.apply_symm_apply β),
    relativeWeylRootPermutation_apply, SplitPinning.titsWeylProjection_titsNormalizerGenerator,
    relativeWeylCharacterAction_mk, SplitPinning.weylAction_titsNormalizerPoint,
    p.isRootDatum.relativeRootEquiv_val, simplePerm, p.rootDatum.root_reflectionPerm]

/-- The actual pinned lifts satisfy the braid relations for the permutations of the root datum. -/
theorem titsNormalizerPoint_satisfiesBraidRelations :
    Langlands.Group.SatisfiesBraidRelations (wsimple p.base) p.titsNormalizerPoint := by
  intro a b
  have h₁ := orderOf_injective (indexPermutation p) (indexPermutation_injective p)
    (p.titsWeylProjection (p.titsNormalizerGenerator a) *
      p.titsWeylProjection (p.titsNormalizerGenerator b))
  have h₂ := orderOf_injective (weylPerms p.base).subtype Subtype.val_injective
    (wsimple p.base a * wsimple p.base b)
  rw [map_mul, indexPermutation_simple, indexPermutation_simple] at h₁
  rw [map_mul] at h₂
  have horder : p.titsBraidExponent a b = orderOf (wsimple p.base a * wsimple p.base b) :=
    h₁.symm.trans h₂
  rw [← horder]
  exact (titsBraid F H p a b).2

/-- Evaluate a reduced word in the chosen simple-reflection lifts. -/
def pinnedWeylRepresentative (w : weylPerms p.base) : normalizerPoints p.inclusion :=
  braidSection p.base p.titsNormalizerPoint w

private def normalizerIndexPermutation : normalizerPoints p.inclusion →* Equiv.Perm p.rootIndex :=
  (indexPermutation p).comp (QuotientGroup.mk' _)

private theorem normalizerIndexPermutation_word (x : List p.base.support) :
    normalizerIndexPermutation p ((x.map p.titsNormalizerPoint).prod) = wordPerm p.base x := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun a _ => indexPermutation_simple p a))

/-- The action of the representative on root characters is the prescribed Weyl permutation. -/
theorem pinnedWeylRepresentative_root (w : weylPerms p.base) (j : p.rootIndex) :
    weylAction p.inclusion (pinnedWeylRepresentative p w) (p.rootDatum.root j) =
      p.rootDatum.root ((w : Equiv.Perm p.rootIndex) j) := by
  have h := normalizerIndexPermutation_word p (reducedWord p.base w)
  rw [wordPerm_reducedWord] at h
  have h' := congrArg (fun e : Equiv.Perm p.rootIndex => p.rootDatum.root (e j)) h
  change p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm
    (relativeWeylRootPermutation p.inclusion (QuotientGroup.mk (pinnedWeylRepresentative p w))
      (p.isRootDatum.relativeRootEquiv j))) = _ at h'
  rw [show ∀ β, p.rootDatum.root (p.isRootDatum.relativeRootEquiv.symm β) = β.val from
    fun β => congrArg Subtype.val (p.isRootDatum.relativeRootEquiv.apply_symm_apply β),
    relativeWeylRootPermutation_apply, relativeWeylCharacterAction_mk,
    p.isRootDatum.relativeRootEquiv_val] at h'
  exact h'

/-- Transport preserving the two bases fixes the rational point of the aligned Weyl
representative when it permutes the actual simple lifts compatibly. -/
theorem pinnedWeylRepresentative_fixed (c : p.rootDatum.Base) {w : weylPerms p.base}
    (hw : ∀ j, (w : Equiv.Perm p.rootIndex) j ∈ c.support ↔ j ∈ p.base.support)
    (s : Equiv.Perm p.rootIndex) (hs : IsWeylLike s (P := p.rootDatum))
    (hb : ∀ j, s j ∈ p.base.support ↔ j ∈ p.base.support)
    (hc : ∀ j, s j ∈ c.support ↔ j ∈ c.support)
    (φ : rationalPoints H →* rationalPoints H)
    (hφ : ∀ a : p.base.support, φ (p.titsNormalizerPoint a) =
      (p.titsNormalizerPoint ⟨s a, (hb a).mpr a.property⟩ : rationalPoints H)) :
    φ (pinnedWeylRepresentative p w) = (pinnedWeylRepresentative p w : rationalPoints H) := by
  let f := (normalizerPoints p.inclusion).subtype
  let t (a : p.base.support) := f (p.titsNormalizerPoint a)
  have hbraid : Langlands.Group.SatisfiesBraidRelations (wsimple p.base) t := by
    intro a b
    have h := congrArg f (titsNormalizerPoint_satisfiesBraidRelations p a b)
    simpa only [map_list_prod, List.map_map, t, Function.comp_def] using h
  have hfix := braidSection_fixed_of_preserves_bases p.base c t hbraid hw s hs hb hc φ hφ
  have he : f (pinnedWeylRepresentative p w) = braidSection p.base t w := by
    unfold pinnedWeylRepresentative braidSection
    rw [map_list_prod, List.map_map]
    rfl
  exact (congrArg φ he).trans (hfix.trans he.symm)

private local instance : Module.Finite ℤ (characterLattice p.torus) :=
  p.isSplitTorus.finite_characterLattice
private local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

/-- The pinned Weyl representative fixes the split Chevalley origin. -/
theorem pinnedWeylRepresentative_fixes_chevalleyOrigin
    {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup F)
    (ω : AddValuation F (WithTop ℝ)) (order : Fˣ → ℝ)
    (horder : ∀ a : Fˣ, ω (a : F) = (order a : WithTop ℝ))
    (hvalues : 3 ≤ (Set.range ω).encard) (w : weylPerms p.base) :
    pinnedWeylRepresentative p w • p.chevalleyApartmentOrigin M ω order horder hvalues =
      p.chevalleyApartmentOrigin M ω order horder hvalues := by
  let E := p.chevalleyApartment M ω order horder hvalues
  let o := p.chevalleyApartmentOrigin M ω order horder hvalues
  let x := p.normalizedSimpleRootParametrizations
  have hsimple (a : p.base.support) : p.titsNormalizerPoint a • o = o := by
    have hzero : o.val (p.rootDatum.root a) (x a).unitPoint = 0 := by
      change (p.chevalleyApartmentOrigin M ω order horder hvalues).val
        (p.rootDatum.root a) ((x a).toRootParametrization.rationalPoint 1) = 0
      rw [p.chevalleyApartmentOrigin_normalizedRootValue, AddValuation.map_one]
    exact E.oppositeFactorPair_smul_eq_self p.isConnectedReductive
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
      (α := ⟨p.rootDatum.root a, p.root_mem_relativeRoots a⟩)
      (x a).unitPoint_mem (x a).unitPoint_ne_one (x a).oppositeFactorPair_spec o hzero
  change ((reducedWord p.base w).map p.titsNormalizerPoint).prod • o = o
  induction reducedWord p.base w with
  | nil => exact one_smul _ _
  | cons a l ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, hsimple]

end TitsRepresentatives

end Langlands.Geometry.Building.ChevalleyWeylAlignment
