import Langlands.Endoscopy.Classification.OrderedProjection
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Diagonal separation and the grid span of projected transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts
open Packet HarmonicAnalysis SimultaneousTransfer LocalGroup.OrderedOrbits
open scoped Classical PointInstances CategoryTheory.MonObj
universe u v w i g r o a b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s)

private def diagonal : ProductTest D x s →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ) :=
  LinearMap.pi Y.groupOrbits.target

private def fullGrid : ProductTest D x s →ₗ[ℂ] Y.Grid :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    Distribution.tensor ((B.group (D.choice x s).pos.key).orbital (Y.groupOrbits.pos i))
      ((B.group (D.choice x s).neg.key).orbital (Y.groupOrbits.neg j))

/-- On the span of connected products, diagonal vanishing forces the entire grid to vanish. -/
theorem DenseRows.separates (h : Y.DenseRows) (k : ProductTest D x s)
    (hk : k ∈ connectedProducts D x s) (hz : ∀ i, Y.groupOrbits.target i k = 0) : Y.grid k = 0 := by
  let v := fun i j t => Y.grid (pair t) i j
  -- A single continuous functional evaluates k at every pair of rows.
  have ex : ∃ L : ((D.E x s).Tests → ℂ) →L[ℂ] ℂ, ∀ i j, L (v i j) = Y.fullGrid k i j := by
    clear hz
    induction hk using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨t,rfl⟩ := hk
      exact ⟨ContinuousLinearMap.proj t, fun _ _ => rfl⟩
    | zero => exact ⟨0,fun i j => by rw [map_zero]; rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨L,hL⟩ := hf
      obtain ⟨M,hM⟩ := hg
      exact ⟨L + M, fun i j => by rw [map_add]; exact congrArg₂ (· + ·) (hL i j) (hM i j)⟩
    | smul c f _ hf =>
      obtain ⟨L,hL⟩ := hf
      exact ⟨c • L, fun i j => by rw [map_smul]; exact congrArg (c • ·) (hL i j)⟩
  obtain ⟨L,hL⟩ := ex
  funext i j
  change Y.fullGrid k i j = 0
  rw [← hL]
  refine (closure_minimal ?_ (isClosed_eq L.continuous (continuous_const (y := (0 : ℂ))))) (h i j)
  rintro _ ⟨δ,c,rfl⟩
  change L (c • v δ δ) = 0
  rw [map_smul, hL, show Y.fullGrid k δ δ = 0 from hz δ, smul_zero]

private theorem single_rectangle (t : (D.E x s).Tests) (hi : Y.InImage (pair t)) :
    Y.Rectangular (Y.grid (pair t)) := by
  intro i j
  obtain ⟨f,hf,hm⟩ := hi
  let c := Y.grid (pair t) i j
  refine ⟨c • f, ?_, ?_⟩
  · intro ho
    constructor
    · intro hp z hz
      change c * f.val z = 0
      rw [(hf ho).1 hp z hz, mul_zero]
    · intro hn z hz
      change c * f.val z = 0
      rw [(hf ho).2 hn z hz, mul_zero]
  · intro δ
    rw [map_smul, smul_eq_mul, hm δ]
    change Y.grid (pair t) i j * Y.grid (pair t) δ δ = _
    simp only [grid, pair, Distribution.tensor_apply_tensor]
    ring

private theorem grid_span_of_values {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (U : Submodule ℂ Q) (v : (D.E x s).Tests → Q) (eval : Q →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ))
    (onPure : ∀ t, eval (v t) = Y.diagonal (pair t))
    (attain : ∀ q ∈ U, Y.Attained (eval q))
    (image : ∀ k, Y.InImage k → Y.diagonal k ∈ U.map eval)
    (sep : ∀ k ∈ connectedProducts D x s, (∀ i, Y.groupOrbits.target i k = 0) → Y.grid k = 0)
    (gen : U ≤ Submodule.span ℂ (Set.range v ∩ (U : Set Q))) : Y.GridSpan := by
  let V := Submodule.span ℂ {M | (∃ h ∈ connectedProducts D x s, Y.grid h = M) ∧
    (Y.Rectangular M ∨ Y.Exchange M)}
  let P := connectedProducts D x s ⊓ V.comap Y.fullGrid
  -- Generate the diagonal values first. Separation will then recover the grid.
  have le : U.map eval ≤ P.map Y.diagonal := by
    rw [Submodule.map_le_iff_le_comap]
    refine gen.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    have hm := attain _ ht
    rw [onPure] at hm
    have hp : pair t ∈ connectedProducts D x s := Submodule.subset_span ⟨t,rfl⟩
    exact ⟨pair t,⟨hp,Submodule.subset_span ⟨⟨_,hp,rfl⟩, Or.inl (Y.single_rectangle t hm)⟩⟩,
      (onPure t).symm⟩
  intro k hk hi
  obtain ⟨h,⟨hh,hv⟩,he⟩ := le (image k hi)
  have hz : Y.fullGrid (h - k) = 0 := sep _ ((connectedProducts D x s).sub_mem hh hk)
    fun i => by rw [map_sub, sub_eq_zero]; exact congrFun he i
  rw [map_sub,sub_eq_zero] at hz
  change Y.fullGrid k ∈ V
  rw [← hz]
  exact hv

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {X : SourceSpace F} {V : StableSpace F} {m : LocalMatching X V}

private theorem read_values (ho : OrderedOrbitalStatement.{g,b}) (ht : Transfer.MatchingStatement.{b})
    (C : Y.GroupChart m) :
    ∃ E : V.tests.Q →ₗ[ℂ] (Y.groupOrbits.Regular → ℂ),
      (∀ t, E (V.tests.classOf (C.target t)) = Y.diagonal (pair t)) ∧
      ∀ f u, C.classes.SourceTest f u → ∀ q : V.tests.Q,
        (∀ δ : m.N.rows V.E, V.tests.eval δ.val q = m.rows.row δ u) →
        ∀ i, (B.group x).orbital (Y.groupOrbits.source i) f = E q i := by
  let J := Function.surjInv C.classes.covers
  have hJ := Function.surjInv_eq C.classes.covers
  have eqv := (ht X.G V.H V.J X.α V.θ V.φ m.N X.D V.E V.S m.A m.measures).2.2
    X.d V.s (fun δ => NormData.consistent (m.reps δ))
  let c := fun δ : m.N.rows V.E => (C.classes.scale δ : ℂ) /
    sqrtDiscriminant V.θ (V.E.project δ.val.val)
  -- The normalized stable integral and transfer sum have the same discriminant factor.
  have cancel (δ : m.N.rows V.E) (z : ℂ) :
      c δ * (sqrtDiscriminant V.θ (V.E.project δ.val.val) * z) =
        (C.classes.scale δ : ℂ) * z := by
    unfold c
    rw [← mul_assoc,div_mul_cancel₀ _ (V.E.discriminant_ne_zero δ.val)]
  refine ⟨LinearMap.pi (fun i => c (J i) • V.tests.eval (J i).val),?_,?_⟩
  · intro t
    funext i
    have hs : B.S.Support (B.P x) s 0 := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have hv := ((ho C.classes (C.onSource 0 hs) (C.onTarget t)).1 (J i)).2
    have hval := (eqv.1 (J i) (m.reps (J i)) (V.S.representatives (J i).val)
      (C.source 0) (C.target t)).1
    change c (J i) * (V.S.tests V.s).orbital (J i).val (C.target t) =
      Y.groupOrbits.target i (pair t)
    rw [hval,cancel,← hv,show C.classes.row (J i) = i from hJ i]
  · intro f u hf q hq i
    let t : (D.E x s).Tests := ⟨⟨0,fun _ _ => rfl⟩,⟨0,fun _ _ => rfl⟩⟩
    have hu := ((ho C.classes hf (C.onTarget t)).1 (J i)).1
    have hv : m.rows.row (J i) u = _ := (eqv.1 (J i) (m.reps (J i))
      (V.S.representatives (J i).val) u (C.target t)).2
    change _ = c (J i) * V.tests.eval (J i).val q
    rw [hq,hv,cancel,← hu,show C.classes.row (J i) = i from hJ i]

/-- Projection suffices whenever diagonal evaluation separates connected product grids. -/
theorem gridSpan_of_projection (ho : OrderedOrbitalStatement.{g,b})
    (ht : Transfer.MatchingStatement.{b}) (Z : LocalFamily.{b,d} F) (laws : DescentLaws.{b})
    (e : Z.Ell) (C : Y.GroupChart (Z.main e))
    (cover : ∀ u, ∃ f, B.S.Support (B.P x) s f ∧ C.classes.SourceTest f u)
    (sep : ∀ k ∈ connectedProducts D x s, (∀ i, Y.groupOrbits.target i k = 0) → Y.grid k = 0)
    (hi : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws))
    (hg : Layers.GeneratedAt (F := Z.diagram laws) e
      (Set.range (fun t => (Z.Y (Z.top e)).tests.classOf (C.target t)))) : Y.GridSpan := by
  obtain ⟨E,hE,hval⟩ := Y.read_values ho ht C
  obtain ⟨T,hT,_,him⟩ := hi
  let U := (Z.diagram laws).projected.map (LinearMap.proj e)
  have eq : U = (LinearMap.range T).map (LinearMap.proj e) := by rw [him.2.1]
  refine Y.grid_span_of_values U (fun t => (Z.Y (Z.top e)).tests.classOf (C.target t)) E
    hE ?_ ?_ sep hg
  · intro q hq
    rw [eq] at hq
    obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hq
    obtain ⟨u,rfl⟩ := Z.X.tests.kernel.mkQ_surjective v
    obtain ⟨f,hf,hu⟩ := cover u
    exact ⟨f,hf,hval f u hu _ (hT e u)⟩
  · rintro k ⟨f,hf,hk⟩
    let u := C.source f
    let q := T (Z.X.tests.classOf u)
    rw [eq]
    refine ⟨q e,⟨q,⟨_,rfl⟩,rfl⟩,?_⟩
    exact funext fun i => (hval f u (C.onSource f hf) (q e) (hT e u) i).symm.trans (hk i)

end Langlands.Endoscopy.Classification.PacketTable.Transfers.OrderedCuts

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
universe u v w i g r o a b d

theorem orderedProjection : OrderedProjectionStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro ho ht F _ _ _ _ _ Z laws e W _ _ K B D x s Y C cover hd
  exact Y.gridSpan_of_projection ho ht Z laws e C cover (OrderedCuts.DenseRows.separates Y hd)

end Langlands.Endoscopy.Classification.PacketTable.Transfers
