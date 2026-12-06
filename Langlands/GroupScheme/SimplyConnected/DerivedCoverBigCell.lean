import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates
import Langlands.GroupScheme.Reductive.IsogenyRootParametrization
import Langlands.GroupScheme.Reductive.SplitBigCellField
import Langlands.GroupScheme.Rational.HighestWeightWordCoordinates
import Langlands.GroupScheme.Reductive.PinnedRootFixedness
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # The big cell of a split reductive group in the root maps of its simply connected cover

Let `p` be a split pinning of a connected reductive group `G` over a field `k`, let `C → D → G`
be its simply connected derived cover with a split pinning `q` on the preimage torus, and let `M`
be a Chevalley model of `C`. The root maps of `G` used here are the Chevalley root
parametrizations of `C` followed by `C → D → G`.

* `rootMap_represents`: the root map of the root `a` of `C` represents the whole root subgroup of
  the matched root of `G`.
* `cellCocharacter`, `latticePairing_cellCocharacter`: the image in the torus of `G` of the sum
  of the positive coroots of `C`; it pairs with the root of `G` matched with `a` to twice the
  height of `a`.
* `cellObj`, `cellCoords_bijective`: the scheme `𝔾ₐᵐ × T × 𝔾ₐⁿ` with its coordinates.
* `isOpenImmersion_cellMap`: the big-cell map
  `(v, t, w) ↦ (∏ x_{-β}(v_β)) t (∏ x_β(w_β))` is an open immersion.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitPinning.DerivedCoverPinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)
  {CD : SplitExistence.ChevalleyData q.pinning.rootDatum q.pinning.base} (M : CD.ChevGroup k)

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of k) 1

/-! ### Root maps -/

/-- The root map `𝔾ₐ → G` of the root `a` of the cover: the Chevalley root parametrization of
`C` followed by `C → D → G`. -/
def rootMap (a : q.pinning.rootIndex) : Ga ⟶ G :=
  (q.pinning.chevalleyRootParametrization M a).hom ≫ π ≫ d

/-- The root map of `a` is equivariant for the pinned torus of `G` with the matched root. -/
theorem rootMap_isTorusEquivariant (a : q.pinning.rootIndex) :
    VectorGroup.IsTorusEquivariant p.inclusion (q.rootMap M a)
      (p.rootDatum.root (q.indexEquiv a)) :=
  SplitPinning.derivedCoverRootEquivariance k G D C p d π h q a _
    (q.pinning.chevalleyRootParametrization M a).torus_equivariant

/-- **Root subgroups of `G`.** The root map of `a` represents the whole root subgroup of `G` of
the matched root: it is finite (a closed immersion followed by an isogeny and a closed
immersion) and equivariant, hence monic, and a monic equivariant additive map of a root without
higher multiples represents the root subgroup. -/
theorem rootMap_represents (a : q.pinning.rootIndex) :
    (RelativeRoot.subgroup p.inclusion (p.rootDatum.root (q.indexEquiv a))).IsRepresentedBy
      (q.rootMap M a) := by
  let x := q.pinning.chevalleyRootParametrization M a
  have he := q.rootMap_isTorusEquivariant M a
  have : IsAffineHom p.torus.toGrp.X.hom := p.isMaximalTorus.2.1.isAffineHom
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsClosedImmersion x.hom.hom.hom.left := x.isClosedSubgroup
  have : IsFinite π.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
  have : IsFinite (q.rootMap M a).hom.hom.left := by
    change IsFinite (x.hom.hom.hom.left ≫ π.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  have hroot : p.rootDatum.root (q.indexEquiv a) ∈ roots p.inclusion := by
    rw [← relativeRoots_eq_roots]
    exact p.root_mem_relativeRoots _
  have : Mono (q.rootMap M a).hom.hom :=
    HomImage.mono_of_noHigherRoots p.isSplitTorus p.inclusion
      (VectorGroup.weightAction (p.rootDatum.root (q.indexEquiv a)))
      (VectorGroup.coordinates (CommRingCat.of k) 1)
      (VectorGroup.isWeightVectorCoordinates_weightAction _) (q.rootMap M a)
      (fun Z z v => he.weightAction_comp Z z v) hroot.1 (p.hasNoHigherRoots _)
  exact he.represents_root p.isConnectedReductive p.isSplitTorus p.isMaximalTorus hroot
    (p.hasNoHigherRoots _)

/-! ### The cocharacter `2ρ^∨` -/

/-- The cocharacter of the pinned torus of `G` given by the sum of the positive coroots of the
cover, pushed to the torus of `G`. -/
def cellCocharacter : cocharacterLattice p.torus :=
  letI : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  BasedBorelExponent.positiveCorootSum q.pinning.rootDatum q.pinning.base ≫
    (q.torusIso.hom ≫ (p.derivedCoverChoice d π h).scToTorus)

/-- The root of `G` matched with `a` pairs with `cellCocharacter` to twice the height of `a`. -/
theorem latticePairing_cellCocharacter (a : q.pinning.rootIndex) :
    latticePairing p.torus (p.rootDatum.root (q.indexEquiv a)) q.cellCocharacter =
      2 * q.pinning.base.height a := by
  let _ : q.pinning.rootDatum.IsReduced := q.pinning.isReduced
  let _ : Fintype q.pinning.rootIndex := Fintype.ofFinite _
  have hcomp : latticePairing p.torus (p.rootDatum.root (q.indexEquiv a)) q.cellCocharacter =
      latticePairing q.pinning.torus (q.pinning.rootDatum.root a)
        (BasedBorelExponent.positiveCorootSum q.pinning.rootDatum q.pinning.base) := by
    rw [latticePairing_apply, latticePairing_apply, cellCocharacter, Category.assoc,
      q.root_eq a]
  rw [hcomp, ← LinearMap.congr_fun₂ q.pinning.isRootDatum.1]
  exact BasedBorelExponent.pairing_root_positiveCorootSum q.pinning.rootDatum q.pinning.base a

/-- Every root of `G` is matched with a root of the cover. -/
theorem relativeRoots_eq_range :
    relativeRoots p.inclusion =
      Set.range fun a : q.pinning.rootIndex => p.rootDatum.root (q.indexEquiv a) := by
  rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1]
  ext β
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨q.indexEquiv.symm j, by simp only [Equiv.apply_symm_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

/-- `cellCocharacter` is generic: it pairs nontrivially with every root of `G`. -/
theorem isGenericCocharacter_cellCocharacter :
    IsGenericCocharacter p.inclusion q.cellCocharacter := by
  intro β hβ
  rw [q.relativeRoots_eq_range] at hβ
  obtain ⟨a, rfl⟩ := hβ
  rw [q.latticePairing_cellCocharacter]
  have := q.pinning.isReduced
  have := q.pinning.base.height_ne_zero a
  omega

/-! ### The cell -/

variable (k) in
/-- The source `𝔾ₐᵐ × T × 𝔾ₐⁿ` of the big-cell map, for a commutative group scheme `T`. -/
abbrev cellObj (T : CommGroupScheme (Spec (CommRingCat.of k))) (m n : ℕ) :
    Over (Spec (CommRingCat.of k)) :=
  ((VectorGroup.groupScheme (CommRingCat.of k) m).X ⊗ T.X) ⊗
    (VectorGroup.groupScheme (CommRingCat.of k) n).X

section Cell

variable {T : CommGroupScheme (Spec (CommRingCat.of k))} {m n : ℕ}

/-- The negative-root coordinates of a point of the cell. -/
def cellNeg {Z : Over (Spec (CommRingCat.of k))} (x : Z ⟶ cellObj k T m n) :
    Fin m → Γ(Z.left, ⊤) :=
  (VectorGroup.coordinates (CommRingCat.of k) m Z (x ≫ fst _ _ ≫ fst _ _)).toAdd

/-- The torus component of a point of the cell. -/
def cellTorus {Z : Over (Spec (CommRingCat.of k))} (x : Z ⟶ cellObj k T m n) : Z ⟶ T.X :=
  x ≫ fst _ _ ≫ snd _ _

/-- The positive-root coordinates of a point of the cell. -/
def cellPos {Z : Over (Spec (CommRingCat.of k))} (x : Z ⟶ cellObj k T m n) :
    Fin n → Γ(Z.left, ⊤) :=
  (VectorGroup.coordinates (CommRingCat.of k) n Z (x ≫ snd _ _)).toAdd

theorem cellNeg_comp {Z W : Over (Spec (CommRingCat.of k))} (f : W ⟶ Z)
    (x : Z ⟶ cellObj k T m n) : cellNeg (f ≫ x) = fun r => f.left.appTop (cellNeg x r) := by
  simp only [cellNeg, Category.assoc, VectorGroup.coordinates_comp]

theorem cellPos_comp {Z W : Over (Spec (CommRingCat.of k))} (f : W ⟶ Z)
    (x : Z ⟶ cellObj k T m n) : cellPos (f ≫ x) = fun r => f.left.appTop (cellPos x r) := by
  simp only [cellPos, Category.assoc, VectorGroup.coordinates_comp]

theorem cellTorus_comp {Z W : Over (Spec (CommRingCat.of k))} (f : W ⟶ Z)
    (x : Z ⟶ cellObj k T m n) : cellTorus (f ≫ x) = f ≫ cellTorus x := by
  simp only [cellTorus, Category.assoc]

/-- On points, the cell is the product of its three coordinates. -/
theorem cellCoords_bijective (Z : Over (Spec (CommRingCat.of k))) :
    Function.Bijective fun x : Z ⟶ cellObj k T m n => (cellNeg x, cellTorus x, cellPos x) := by
  constructor
  · intro x x' hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have e1 : x ≫ fst _ _ ≫ fst _ _ = x' ≫ fst _ _ ≫ fst _ _ :=
      (VectorGroup.coordinates _ m Z).injective (Multiplicative.toAdd.injective h1)
    have e3 : x ≫ snd _ _ = x' ≫ snd _ _ :=
      (VectorGroup.coordinates _ n Z).injective (Multiplicative.toAdd.injective h3)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ e3
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa only [Category.assoc] using e1
    · simpa only [cellTorus, Category.assoc] using h2
  · rintro ⟨v, t, w⟩
    refine ⟨lift (lift ((VectorGroup.coordinates _ m Z).symm (Multiplicative.ofAdd v)) t)
      ((VectorGroup.coordinates _ n Z).symm (Multiplicative.ofAdd w)), ?_⟩
    simp only [cellNeg, cellTorus, cellPos, lift_fst_assoc, lift_fst, lift_snd,
      MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- The coordinate triple of the cell, in the form used by the big-cell criterion. -/
theorem cellCoords_bijective' (Z : Over (Spec (CommRingCat.of k))) :
    Function.Bijective fun z : Z ⟶ cellObj k T m n =>
      ((fun r => z.left.appTop (cellNeg (𝟙 (cellObj k T m n)) r)),
        z ≫ cellTorus (𝟙 (cellObj k T m n)),
        (fun r => z.left.appTop (cellPos (𝟙 (cellObj k T m n)) r))) := by
  have e : (fun z : Z ⟶ cellObj k T m n =>
      ((fun r => z.left.appTop (cellNeg (𝟙 (cellObj k T m n)) r)),
        z ≫ cellTorus (𝟙 (cellObj k T m n)),
        (fun r => z.left.appTop (cellPos (𝟙 (cellObj k T m n)) r)))) =
      fun x => (cellNeg x, cellTorus x, cellPos x) := by
    funext z
    rw [← cellNeg_comp, ← cellTorus_comp, ← cellPos_comp, Category.comp_id]
  rw [e]
  exact cellCoords_bijective Z

end Cell

/-! ### The big-cell map -/

variable {m n : ℕ} (neg : Fin m ≃ {a // ¬ q.pinning.base.IsPos a})
  (pos : Fin n ≃ {a // q.pinning.base.IsPos a})

/-- The big-cell map `𝔾ₐᵐ × T × 𝔾ₐⁿ → G`,
`(v, t, w) ↦ (∏ᵣ x_{neg r}(v r)) t (∏ᵣ x_{pos r}(w r))`, for the root maps `rootMap`. -/
def cellMap : cellObj k p.torus m n ⟶ G.X :=
  LocalSplitCell.orderedProduct (q.rootMap M) (fun r => (neg r : q.pinning.rootIndex)) _
      (cellNeg (𝟙 _)) *
    (cellTorus (𝟙 _) ≫ p.inclusion.hom.hom) *
    LocalSplitCell.orderedProduct (q.rootMap M) (fun r => (pos r : q.pinning.rootIndex)) _
      (cellPos (𝟙 _))

private theorem range_neg :
    Set.range (fun r => p.rootDatum.root (q.indexEquiv (neg r : q.pinning.rootIndex))) =
      {β | β ∈ relativeRoots p.inclusion ∧ latticePairing p.torus β q.cellCocharacter < 0} := by
  have := q.pinning.isReduced
  ext β
  rw [Set.mem_ofPred_eq, q.relativeRoots_eq_range]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [q.latticePairing_cellCocharacter]
    have h1 := (neg r).2
    rw [RootPairing.Base.isPos_iff] at h1
    have h2 := q.pinning.base.height_ne_zero (neg r : q.pinning.rootIndex)
    omega
  · rintro ⟨⟨a, rfl⟩, hlt⟩
    rw [q.latticePairing_cellCocharacter] at hlt
    refine ⟨neg.symm ⟨a, ?_⟩, ?_⟩
    · rw [RootPairing.Base.isPos_iff]
      omega
    · simp

private theorem range_pos :
    Set.range (fun r => p.rootDatum.root (q.indexEquiv (pos r : q.pinning.rootIndex))) =
      {β | β ∈ relativeRoots p.inclusion ∧ 0 < latticePairing p.torus β q.cellCocharacter} := by
  have := q.pinning.isReduced
  ext β
  rw [Set.mem_ofPred_eq, q.relativeRoots_eq_range]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [q.latticePairing_cellCocharacter]
    have h1 := (pos r).2
    rw [RootPairing.Base.isPos_iff] at h1
    omega
  · rintro ⟨⟨a, rfl⟩, hlt⟩
    rw [q.latticePairing_cellCocharacter] at hlt
    refine ⟨pos.symm ⟨a, ?_⟩, ?_⟩
    · rw [RootPairing.Base.isPos_iff]
      omega
    · simp

/-- **The big cell.** The big-cell map `𝔾ₐᵐ × T × 𝔾ₐⁿ → G` in the root maps of the simply
connected cover, for enumerations of the negative and the positive roots, is an open immersion
(Milne, *Algebraic Groups*, Thm. 21.84, through the big cell over a field
`SplitBigCell.isOpenImmersion_of_points`). -/
theorem isOpenImmersion_cellMap : IsOpenImmersion (q.cellMap M neg pos).left := by
  have hinj : Function.Injective
      (fun a : q.pinning.rootIndex => p.rootDatum.root (q.indexEquiv a)) :=
    p.rootDatum.root.injective.comp q.indexEquiv.injective
  exact SplitBigCell.isOpenImmersion_of_points G p.isConnectedReductive p.torus p.isSplitTorus
    p.inclusion p.isMaximalTorus q.cellCocharacter q.isGenericCocharacter_cellCocharacter
    p.reducedRays (q.rootMap M) (fun r => (neg r : q.pinning.rootIndex))
    (fun r => (pos r : q.pinning.rootIndex))
    (fun r => p.rootDatum.root (q.indexEquiv (neg r : q.pinning.rootIndex)))
    (hinj.comp (Subtype.val_injective.comp neg.injective)) (q.range_neg neg)
    (fun r => q.rootMap_represents M _)
    (fun r => p.rootDatum.root (q.indexEquiv (pos r : q.pinning.rootIndex)))
    (hinj.comp (Subtype.val_injective.comp pos.injective)) (q.range_pos pos)
    (fun r => q.rootMap_represents M _)
    (cellObj k p.torus m n) (cellNeg (𝟙 _)) (cellTorus (𝟙 _)) (cellPos (𝟙 _))
    cellCoords_bijective'

end Langlands.GroupScheme.SplitPinning.DerivedCoverPinning
