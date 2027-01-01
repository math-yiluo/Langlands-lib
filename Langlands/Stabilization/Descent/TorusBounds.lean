import Langlands.Stabilization.Descent.SharpEdge
import Langlands.Stabilization.Descent.FiniteLevels
import Langlands.Stabilization.Descent.DescentObstruction

/-! # Relative torus bounds from the two adelic diagrams -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj RestrictedProduct Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Descent

open GroupScheme Global AdelicGroupPoints TwistedElliptic DescentFibre DescentDiagram

variable {F : Type} [Field F] [NumberField F]

/-- A family containing almost every coordinate of each adelic point
contains the reference subgroups almost everywhere. Choose a single product
point witnessing all possible failures. -/
theorem Levels.eventually_le {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (L : Levels F G) (U : ∀ i, Subgroup (PlaceGroupPoints F G i))
    (hu : ∀ x : AdelicGroupPoints F G, ∀ᶠ i in cofinite, atPlace F G i x ∈ U i) :
    ∀ᶠ i in cofinite, L.localGroup i ≤ U i := by
  have hex (i) : ∃ x : L.localGroup i, (x.val ∈ U i → L.localGroup i ≤ U i) := by
    by_cases hi : L.localGroup i ≤ U i
    · exact ⟨1, fun _ => hi⟩
    change ¬ (∀ ⦃x⦄, x ∈ L.localGroup i → x ∈ U i) at hi
    push Not at hi
    obtain ⟨x, hx, h⟩ := hi
    exact ⟨⟨x, hx⟩, fun h' => (h h').elim⟩
  choose x hx using hex
  let p := L.integral.compactProductLift
  filter_upwards [hu (p.lift x)] with i hi
  exact hx i ((show atPlace F G i (p.lift x) = (x i).val from p.eval_lift x i) ▸ hi)

/-- Fit the level inside prescribed open subgroups. -/
theorem Levels.exists_le {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (U : ∀ i, Subgroup (PlaceGroupPoints F G i))
    (ho : ∀ i, IsOpen (U i : Set (PlaceGroupPoints F G i)))
    (hu : ∀ x : AdelicGroupPoints F G, ∀ᶠ i in cofinite, atPlace F G i x ∈ U i) :
    ∃ L : Levels F G, ∀ i, L.localGroup i ≤ U i := by
  let L := Levels.standard F G
  have he : ∀ᶠ i in cofinite, L.localGroup i ⊓ U i = L.localGroup i :=
    (L.eventually_le U hu).mono fun _ h => inf_eq_left.mpr h
  exact ⟨L.modify (fun i => L.localGroup i ⊓ U i) (fun i => (L.isOpen i).inter (ho i)) he,
    fun _ => inf_le_right⟩

namespace RelativeTori

variable {X Y B C : CommGroupScheme (Spec (CommRingCat.of F))}
    (hB : IsTorus B.toGrp) (hC : IsTorus C.toGrp) (g : B.toGrp ⟶ C.toGrp)

private theorem reflect_open {A Q : Type} [Group A] [TopologicalSpace A]
    [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (f : A →* Q) (hf : IsOpenMap f) (H : Subgroup Q) (h : ∀ᶠ x in 𝓝 1, f x ∈ H) :
    IsOpen (H : Set Q) := by
  apply H.isOpen_of_mem_nhds (g := 1)
  have h1 := hf.image_mem_nhds (s := {x | f x ∈ H}) (x := 1) h
  rw [map_one] at h1
  exact mem_of_superset h1 (Set.image_subset_iff.mpr fun _ hx => hx)

/-- The actual open edge and one product of local levels supply all the
bounds, including compact representatives. -/
theorem bounds_of_product [IsAffine Y.toGrp.X.left] (V : Finset (Place F))
    (H : Subgroup (pair hB hC g).classes.H0) (L : Levels F Y.toGrp)
    (f : AdelicGroupPoints F Y.toGrp →ₜ* (pair hB hC g).classes.H0) (hf : IsOpenMap f)
    (h : ∀ x, (∀ i, atPlace F Y.toGrp i x ∈ L.localGroup i) → f x ∈ H) :
    DescentObstruction.Bounds V H := by
  have ho := reflect_open f.toMonoidHom hf H (L.neighbourhood.mono h)
  let : ∀ i, CommGroup (PlaceGroupPoints F Y.toGrp i) := fun _ => Hom.commGroup
  let τ := f.toMonoidHom.comp L.assemble
  refine ⟨PlaceGroupPoints F Y.toGrp, inferInstance, inferInstance, inferInstance,
    L.localGroup, L.localGroup, τ, L.isOpen, fun i _ => L.isOpen i, ?_, ?_, ?_, ?_⟩
  · intro U hu
    exact reflect_open τ (hf.comp L.isOpenMap) U (hu.mem_nhds (U.comap τ).one_mem)
  · intro i _ t ht
    change f (L.assemble _) ∈ H
    rw [L.assemble_single]
    apply h
    intro j
    by_cases hji : j = i
    · subst j; rwa [atPlace_ofPlace_same]
    rw [atPlace_ofPlace_of_ne F _ i j hji]
    exact (L.localGroup j).one_mem
  · intro x hx hx'
    apply h (L.assemble x)
    intro i
    rw [L.atPlace_assemble]
    by_cases hi : i ∈ V
    · rw [hx i hi]; exact (L.localGroup i).one_mem
    exact hx' i hi
  · obtain ⟨R, _, hc, hr⟩ := representatives hB hC g H ho
    exact ⟨R, hc, hr⟩

/-- Compatibility of the third arrow with restriction to integral
abelianizations away from the selected places. -/
structure IntegralRestriction (V : Finset (Place F)) {T : Outside V → Type}
    [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
    {Q : Type} [CommGroup Q] [TopologicalSpace Q]
    (f : AdelicGroupPoints F Y.toGrp →ₜ* Q) (q₃ : (∀ v, T v) →ₜ* Q) where
  U : ∀ i, OpenSubgroup (PlaceGroupPoints F Y.toGrp i)
  almost : ∀ x : AdelicGroupPoints F Y.toGrp, ∀ᶠ i in cofinite, atPlace F Y.toGrp i x ∈ U i
  ab : ∀ v : Outside V, U (.inr v.val) →* T v
  commutes : ∀ x : AdelicGroupPoints F Y.toGrp,
    (∀ i ∈ V, atPlace F Y.toGrp i x = 1) →
    ∀ h : ∀ i ∉ V, atPlace F Y.toGrp i x ∈ U i,
    f x = q₃ (fun v => ab v ⟨_, h _ v.property⟩)

/-- Use the open edge out of `Y` and the local images of `X` at the selected
places. One global point of `X` removes all the selected coordinates. -/
theorem bounds (hX : IsTorus X.toGrp) (hY : IsTorus Y.toGrp)
    (p : X.toGrp ⟶ Y.toGrp) (hp : Surjective p.hom.hom.left)
    (n : Y.toGrp ⟶ C.toGrp) (hn : Surjective n.hom.hom.left)
    (hc : GeometricallyConnected n.hom.hom.left)
    {V : Finset (Place F)} {T : Outside V → Type} [∀ v, CommGroup (T v)] [∀ v, TopologicalSpace (T v)]
    {Q₁ Q₂ : Type} [CommGroup Q₁] [CommGroup Q₂] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    (q₁ : Q₁ →ₜ* (pair hB hC g).classes.H0) (q₂ : Q₂ →ₜ* (pair hB hC g).classes.H0)
    (q₃ : (∀ v, T v) →ₜ* (pair hB hC g).classes.H0)
    (a : AdelicGroupPoints F X.toGrp →* Q₂)
    (ha : ∀ x, sharpEdge hB hC g n (AdelicGroupPoints.map F _ _ p x) = q₂ (a x))
    (R : IntegralRestriction V (sharpEdge hB hC g n) q₃) :
    DescentObstruction.Bounds V (imageGroup q₁ q₂ q₃) := by
  have := hX.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hY.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hY.smooth
  have : IsAffine X.toGrp.X.left := isAffine_of_isAffineHom X.toGrp.X.hom
  have : IsAffine Y.toGrp.X.left := isAffine_of_isAffineHom Y.toGrp.X.hom
  let U := fun i => if i ∈ V then (localMap p i).range else (R.U i).toSubgroup
  have ho (i) : IsOpen (U i : Set (PlaceGroupPoints F Y.toGrp i)) := by
    by_cases hi : i ∈ V
    · rw [show U i = _ from ite_eq_left hi]
      exact (isOpenMap_localMap hX hY p hp i).isOpen_range
    rw [show U i = _ from ite_eq_right hi]
    exact (R.U i).isOpen
  have hu (x : AdelicGroupPoints F Y.toGrp) : ∀ᶠ i in cofinite, atPlace F Y.toGrp i x ∈ U i := by
    filter_upwards [V.finite_toSet.compl_mem_cofinite, R.almost x] with i hi hi'
    rwa [show U i = _ from ite_eq_right hi]
  obtain ⟨L, hL⟩ := Levels.exists_le U ho hu
  apply bounds_of_product hB hC g V _ L _ (isOpenMap_sharpEdge hB hC g hY n hn hc)
  intro x hx
  have hex (i) : ∃ y : PlaceGroupPoints F X.toGrp i,
      (i ∈ V → localMap p i y = atPlace F Y.toGrp i x) ∧ (i ∉ V → y = 1) := by
    by_cases hi : i ∈ V
    · have hm := hL i (hx i)
      rw [show U i = _ from ite_eq_left hi] at hm
      obtain ⟨y, hy⟩ := hm
      exact ⟨y, fun _ => hy, fun h => (h hi).elim⟩
    exact ⟨1, fun h => (hi h).elim, fun _ => rfl⟩
  choose y hy using hex
  obtain ⟨z, hz⟩ := exists_atPlace_eq_of_eventually_one F X.toGrp y
    (by filter_upwards [V.finite_toSet.compl_mem_cofinite] with i hi using (hy i).2 hi)
  let w := AdelicGroupPoints.map F _ _ p z
  have hw (i) : atPlace F Y.toGrp i w = localMap p i (y i) := by
    unfold w
    rw [atPlace_map, hz]
    rfl
  have hv (i) (hi : i ∈ V) : atPlace F Y.toGrp i (x / w) = 1 := by
    rw [map_div, hw, (hy i).1 hi, div_self']
  have hout (i) (hi : i ∉ V) : atPlace F Y.toGrp i (x / w) ∈ R.U i := by
    rw [map_div, hw, (hy i).2 hi, map_one, div_one]
    have hm := hL i (hx i)
    rwa [show U i = _ from ite_eq_right hi] at hm
  let H := imageGroup q₁ q₂ q₃
  have h₂ : sharpEdge hB hC g n w ∈ H := by
    apply (show q₂.toMonoidHom.range ≤ H from le_sup_right.trans le_sup_left)
    exact ⟨a z, (ha z).symm⟩
  have h₃ : sharpEdge hB hC g n (x / w) ∈ H := by
    apply (show q₃.toMonoidHom.range ≤ H from le_sup_right)
    exact ⟨_, (R.commutes _ hv hout).symm⟩
  rw [map_div] at h₃
  simpa only [div_mul_cancel] using H.mul_mem h₃ h₂

end RelativeTori

end Langlands.Stabilization.Descent
