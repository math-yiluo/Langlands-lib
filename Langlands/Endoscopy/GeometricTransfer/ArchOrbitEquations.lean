import Langlands.Endoscopy.GeometricTransfer.ArchOrbitCover
import Langlands.Group.AlgebraicMatrixPowers
import Langlands.Group.CompactMatrixZariskiClosure

/-! # Polynomial equations for matrices conjugating into a subgroup -/

noncomputable section
open Set MvPolynomial Matrix Langlands.GroupScheme.GeneralLinear
open Langlands.Group.AlgebraicMatrixPowers
open scoped Topology
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.PreconnectedCover

variable {F : Type*} [RCLike F] {I : Type*}

private def combine (x : I ⊕ I → ℝ) (i : I) : F :=
  (x (.inl i) : F) + (x (.inr i) : F) * RCLike.I

private theorem parts (p : MvPolynomial I F) :
    ∃ a b : MvPolynomial (I ⊕ I) ℝ, ∀ x,
      eval x a = RCLike.re (eval (combine x) p) ∧
      eval x b = RCLike.im (eval (combine x) p) := by
  have var (i : I) (x : I ⊕ I → ℝ) :
      x (.inl i) = RCLike.re (combine (F := F) x i) ∧
      x (.inr i) * RCLike.im (RCLike.I : F) = RCLike.im (combine (F := F) x i) := by
    simp [combine, RCLike.mul_im, RCLike.mul_re]
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (RCLike.re c), C (RCLike.im c), fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, d, hcd⟩ := hq
    exact ⟨a + c, b + d, fun x => by simp [(hab x).1, (hab x).2, (hcd x).1, (hcd x).2]⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    let c : MvPolynomial (I ⊕ I) ℝ := X (.inl i)
    let d : MvPolynomial (I ⊕ I) ℝ := X (.inr i) * C (RCLike.im (RCLike.I : F))
    refine ⟨a * c - b * d, a * d + b * c, fun x => ?_⟩
    have hc : eval x c = RCLike.re (combine (F := F) x i) := by simpa [c] using (var i x).1
    have hd : eval x d = RCLike.im (combine (F := F) x i) := by simpa [d] using (var i x).2
    simp only [map_add, map_sub, map_mul, (hab x).1, (hab x).2, hc, hd, eval_X,
      RCLike.mul_im, RCLike.mul_re, and_self]

/-- Cover a real or complex affine algebraic locus via real coordinates. -/
def rcLike [Finite I] (P : Set (MvPolynomial I F)) :
    PreconnectedCover {x : I → F | ∀ p ∈ P, eval x p = 0} := by
  classical
  choose a b hab using parts (I := I) (F := F)
  let Q := a '' P ∪ b '' P
  let S := {x : I → F | ∀ p ∈ P, eval x p = 0}
  have hQ : {x | ∀ p ∈ Q, eval x p = 0} = combine ⁻¹' S := by
    ext x
    change (∀ p ∈ Q, eval x p = 0) ↔ ∀ p ∈ P, eval (combine x) p = 0
    constructor
    · intro h p hp
      apply RCLike.ext
      · rw [← (hab p x).1, h _ (Or.inl ⟨p, hp, rfl⟩), map_zero]
      · rw [← (hab p x).2, h _ (Or.inr ⟨p, hp, rfl⟩), map_zero]
    · rintro h _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · rw [(hab p x).1, h p hp, map_zero]
      · rw [(hab p x).2, h p hp, map_zero]
  have surj : Function.Surjective (combine (I := I) (F := F)) := by
    intro x
    refine ⟨Sum.elim (fun i => RCLike.re (x i)) (fun i => RCLike.im (x i)), ?_⟩
    funext i
    exact RCLike.re_add_im (x i)
  have hc : Continuous (combine (I := I) (F := F)) :=
    continuous_pi fun i => (RCLike.continuous_ofReal.comp (continuous_apply (Sum.inl i : I ⊕ I))).add
      ((RCLike.continuous_ofReal.comp (continuous_apply (Sum.inr i : I ⊕ I))).mul continuous_const)
  exact (real Q).map combine hc.continuousOn (by rw [hQ, image_preimage_eq _ surj])

/-- Regard a cover of a set as a cover of its subtype. -/
def onSubtype {X : Type*} [TopologicalSpace X] {S : Set X} (A : PreconnectedCover S) :
    PreconnectedCover (univ : Set S) where
  sets := (fun Z => (Subtype.val : S → X) ⁻¹' Z) '' A.sets
  finite := A.finite.image _
  inside _ _ := subset_univ _
  connected := by
    rintro _ ⟨Z, hz, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
      Subtype.range_val, inter_eq_left.mpr (A.inside _ hz)]
    exact A.connected Z hz
  covers x _ := by
    obtain ⟨Z, hz, hx⟩ := A.covers _ x.property
    exact ⟨_, ⟨Z, hz, rfl⟩, hx⟩

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Finite preconnected cover for equations in the entries of an invertible
matrix and its inverse. -/
def generalLinear (P : Set (MvPolynomial (Coordinate n) F)) :
    PreconnectedCover {g : GL n F | ∀ p ∈ P, eval (values g) p = 0} := by
  have : Finite (Coordinate n) := Langlands.Group.CompactMatrixZariski.finite_coordinate
  let S := {x : Coordinate n → F | ∀ p ∈ P ∪ relations n F, eval x p = 0}
  let f (x : S) : GL n F :=
    { val := (aeval (R := F) x.val).mapMatrix (genericMatrix n F)
      inv := (aeval (R := F) x.val).mapMatrix (genericInverse n F)
      val_inv := by
        apply sub_eq_zero.mp
        rw [← map_mul, ← map_one (aeval (R := F) x.val).mapMatrix, ← map_sub]
        ext i j
        exact x.property _ (Or.inr (Or.inl ⟨(i,j), rfl⟩))
      inv_val := by
        apply sub_eq_zero.mp
        rw [← map_mul, ← map_one (aeval (R := F) x.val).mapMatrix, ← map_sub]
        ext i j
        exact x.property _ (Or.inr (Or.inr ⟨(i,j), rfl⟩)) }
  have hval (x : S) : values (f x) = x.val := by
    funext κ
    cases κ with
    | entry i j => exact aeval_X _ _
    | inverseEntry i j => exact aeval_X _ _
  have hf : Continuous f := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_matrix
      intro i j
      exact ((continuous_apply (Coordinate.entry i j)).comp continuous_subtype_val).congr
        (fun x => (congrFun (hval x) (.entry i j)).symm)
    · apply continuous_matrix
      intro i j
      exact ((continuous_apply (Coordinate.inverseEntry i j)).comp continuous_subtype_val).congr
        (fun x => (congrFun (hval x) (.inverseEntry i j)).symm)
  refine (rcLike (P ∪ relations n F)).onSubtype.map f hf.continuousOn ?_
  ext g
  constructor
  · rintro ⟨x, _, rfl⟩ p hp
    rw [hval]
    exact x.property p (Or.inl hp)
  · intro hg
    have he : values g ∈ S := by
      have h := ideal_le_ker (aeval (R := F) (values g))
        (by rw [aeval_mapMatrix_genericMatrix, aeval_mapMatrix_genericInverse]; exact g.val_inv)
        (by rw [aeval_mapMatrix_genericInverse, aeval_mapMatrix_genericMatrix]; exact g.inv_val)
      rintro p (hp | hp)
      · exact hg p hp
      · exact RingHom.mem_ker.mp (h (Ideal.subset_span hp))
    refine ⟨⟨values g, he⟩, mem_univ _, ?_⟩
    exact Units.ext (aeval_mapMatrix_genericMatrix g)

private def conjugated (s : GL n F) (k : Coordinate n) : MvPolynomial (Coordinate n) F :=
  match k with
  | .entry i j => (genericMatrix n F * (C (σ := Coordinate n)).mapMatrix s.val * genericInverse n F) i j
  | .inverseEntry i j => (genericMatrix n F * (C (σ := Coordinate n)).mapMatrix (s⁻¹).val * genericInverse n F) i j

private theorem eval_conjugated (s g : GL n F) :
    (fun i => aeval (values g) (conjugated s i)) = values (g * s * g⁻¹) := by
  have h (a : GL n F) :
      (aeval (values g)).mapMatrix (genericMatrix n F * (C (σ := Coordinate n)).mapMatrix a.val * genericInverse n F) =
        (g * a * g⁻¹).val := by
    have hC : (aeval (R := F) (values g)).mapMatrix (C.mapMatrix a.val) = a.val := by
      ext i j
      exact aeval_C _ _
    rw [map_mul, map_mul, hC, aeval_mapMatrix_genericMatrix, aeval_mapMatrix_genericInverse]
    rfl
  funext i
  cases i with
  | entry i j => exact congrArg (fun m => m i j) (h s)
  | inverseEntry i j =>
    have he : (g * s * g⁻¹)⁻¹ = g * s⁻¹ * g⁻¹ := by group
    rw [values, he]
    exact congrArg (fun m => m i j) (h s⁻¹)

/-- Matrices conjugating a fixed element into the polynomial subgroup `H`. -/
def conjugators (H : Subgroup (GL n F)) (hH : IsPolynomiallyDefined H) (s : GL n F) :
    PreconnectedCover {g : GL n F | g * s * g⁻¹ ∈ H} := by
  let P := hH.choose
  have he : {g : GL n F | g * s * g⁻¹ ∈ H} =
      {g | ∀ p ∈ bind₁ (conjugated s) '' P, eval (values g) p = 0} := by
    ext g
    rw [mem_ofPred_eq, hH.choose_spec, mem_ofPred_eq, forall_mem_image]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro _
    change eval (values (g * s * g⁻¹)) p = 0 ↔ aeval (values g) (bind₁ (conjugated s) p) = 0
    rw [aeval_bind₁, eval_conjugated]
    rfl
  exact he.symm ▸ generalLinear _

/-- A local conjugacy criterion suffices to split the intersection of an
ambient conjugacy class with `H` into finitely many `H`-classes. -/
theorem finite_conjugacy (H : Subgroup (GL n F)) (hH : IsPolynomiallyDefined H)
    (h : ∀ a ∈ H, ∀ᶠ u in 𝓝 (1 : GL n F),
      u * a * u⁻¹ ∈ H → ∃ v ∈ H, v * a * v⁻¹ = u * a * u⁻¹) (s : GL n F) :
    ∃ B ⊆ (H : Set (GL n F)), B.Finite ∧
      ∀ x ∈ H, (∃ g : GL n F, g * s * g⁻¹ = x) →
        ∃ y ∈ B, ∃ v ∈ H, v * y * v⁻¹ = x := by
  let a := fun g : GL n F => g * s * g⁻¹
  let S := {g | a g ∈ H}
  let R := fun g k => ∃ v ∈ H, v * a g * v⁻¹ = a k
  have hl (g) (hg : g ∈ S) : ∀ᶠ k in 𝓝[S] g, R g k := by
    have hc : Filter.Tendsto (fun k => k * g⁻¹) (𝓝[S] g) (𝓝 1) := by
      simpa [ContinuousWithinAt] using (continuousWithinAt_id (s := S) (x := g)).mul_const g⁻¹
    filter_upwards [hc.eventually (h (a g) hg), self_mem_nhdsWithin] with k hk hkS
    have he : k * g⁻¹ * a g * (k * g⁻¹)⁻¹ = a k := by unfold a; group
    rw [he] at hk
    exact hk hkS
  have ht : ∀ g k l, g ∈ S → k ∈ S → l ∈ S → R g k → R k l → R g l := by
    rintro g k l _ _ _ ⟨v, hv, he⟩ ⟨w, hw, hw'⟩
    refine ⟨w * v, H.mul_mem hw hv, ?_⟩
    rw [← hw', ← he]
    group
  have hs : ∀ g k, g ∈ S → k ∈ S → R g k → R k g := by
    rintro g k _ _ ⟨v, hv, he⟩
    refine ⟨v⁻¹, H.inv_mem hv, ?_⟩
    rw [← he]
    group
  obtain ⟨B, sub, fin, cov⟩ := (conjugators H hH s).representatives R hl ht hs
  refine ⟨a '' B, image_subset_iff.mpr sub, fin.image _, ?_⟩
  rintro _ hx ⟨g, rfl⟩
  obtain ⟨k, hk, hkg⟩ := cov g hx
  exact ⟨a k, mem_image_of_mem a hk, hkg⟩

end Langlands.Endoscopy.GeometricTransfer.PreconnectedCover
