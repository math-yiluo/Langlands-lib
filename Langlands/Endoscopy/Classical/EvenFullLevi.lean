import Langlands.Endoscopy.Classical.TitsEvenSpecialTransport
import Langlands.Group.GL.ParabolicQuotient
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Topological Levi coordinates on the full even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (Cuts StandardFlag Index Space full pairing)
open EvenOrthogonal.MatrixModel (coord Coord basis cells)
open EvenOrthogonal.MatrixModel.Comparison (coordEquiv)
open scoped Langlands.PadicField.CanonicalLocalField PadicFull

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m n : ℕ} {d : F.Carrierˣ}

attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

theorem isClosed_fullM (s : StandardFlag m d) : IsClosed (fullM s : Set (fullPoints m d)) :=
  (Aubert.General.isClosed_conjugateSubgroup (basis (stableFlag s))
    ((SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).isClosed_leviSubgroup
      F.Carrier)).preimage continuous_subtype_val

namespace FullLevi

/-- The rational-to-matrix identification in the coordinates of the form. -/
def chart (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ) : full m d ≃* fullPoints m d :=
  (fullComparison F m d).choose

theorem chart_apply (g : full m d) (i j : Index m) :
    (chart F m d g).val.val (coord m i) (coord m j) = g.val (Pi.single j 1) i :=
  ((fullComparison F m d).choose_spec.1 g i j).trans (LinearMap.toMatrix'_apply _ _ _)

theorem chart_special (g : full m d) :
    chart F m d g ∈ special m d ↔ EvenOrthogonal.det m d g = 1 := by
  have he : (EvenOrthogonal.special m d).map (chart F m d).toMonoidHom = special m d :=
    (fullComparison F m d).choose_spec.2.1
  rw [← he]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain rfl := (chart F m d).injective h
    exact ha
  · exact fun h => ⟨g,h,rfl⟩

/-- Restrict the change of coordinates to the Levi. -/
def onLevi (s : StandardFlag m d) : s.levi ≃* fullM s :=
  (Subgroup.equivMapOfInjective _ (chart F m d).toMonoidHom (chart F m d).injective).trans
    (MulEquiv.subgroupCongr ((fullComparison F m d).choose_spec.2.2.2 s).2)

theorem onLevi_val (s : StandardFlag m d) (g : s.levi) :
    (onLevi s g).val = chart F m d g.val := rfl

private theorem continuous_paired (c : Cuts n) (u v : ℕ → Space m F.Carrier)
    (x : Space m F.Carrier) :
    Continuous fun a : c.Blocks F.Carrier => c.pairedAction d u v a x := by
  unfold Cuts.pairedAction
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_
  have hv := Units.continuous_val.comp (continuous_apply (A := fun b : c.ends =>
    GeneralLinear (c.width b) F.Carrier) b)
  have hi := Units.continuous_coe_inv.comp (continuous_apply (A := fun b : c.ends =>
    GeneralLinear (c.width b) F.Carrier) b)
  exact (((hv.matrix_elem i j).mul continuous_const).smul continuous_const).add
    (((hi.matrix_elem j i).mul continuous_const).smul continuous_const)

private theorem continuous_chart_symm (x : Space n F.Carrier) (i : Index n) :
    Continuous fun g : fullPoints n d => ((chart F n d).symm g).val x i := by
  have h (g : fullPoints n d) : ((chart F n d).symm g).val x i =
      ∑ j, g.val.val (coord n i) (coord n j) * x j := by
    obtain ⟨y, rfl⟩ := (chart F n d).surjective g
    rw [MulEquiv.symm_apply_apply]
    have hm : (EvenOrthogonal.matrix y).mulVec x = y.val x := LinearMap.toMatrix'_mulVec _ _
    rw [← hm]
    simp only [Matrix.mulVec, dotProduct, chart_apply, EvenOrthogonal.matrix,
      LinearMap.toMatrix'_apply]
    rfl
  simp_rw [h]
  exact continuous_finsetSum _ fun j _ =>
    (((Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _).mul continuous_const)

private theorem continuous_block (c : Cuts m) (x : Space m F.Carrier) :
    Continuous fun z : c.Blocks F.Carrier × fullPoints (m-c.last) d =>
      c.blockAction z.1 ((chart F _ d).symm z.2) x := by
  unfold Cuts.blockAction
  refine ((continuous_paired _ _ _ _).comp continuous_fst).add (continuous_finsetSum _ fun i _ => ?_)
  apply continuous_pi
  intro j
  by_cases h : j = c.shift i
  · subst j
    simp only [Pi.single_eq_same]
    exact (continuous_chart_symm _ i).comp continuous_snd
  · simp only [Pi.single_eq_of_ne h]
    exact continuous_const

private def topological {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SigmaCompactSpace A] (s : StandardFlag m d) (e : A ≃* s.levi)
    (he : ∀ x : Space m F.Carrier, Continuous fun a => (e a).val.val x) : A ≃ₜ* fullM s := by
  let f := e.trans (onLevi s)
  have hv : Continuous fun a => (f a).val.val.val := by
    apply continuous_matrix
    intro i j
    obtain ⟨i, rfl⟩ := (coordEquiv m).surjective i
    obtain ⟨j, rfl⟩ := (coordEquiv m).surjective j
    change Continuous fun a => (chart F m d (e a).val).val.val (coord m i) (coord m j)
    simp_rw [chart_apply]
    exact (continuous_apply i).comp (he _)
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hv, ?_⟩) _) _
    convert hv.comp continuous_inv using 1
    ext a : 1
    exact congrArg (fun g : fullM s => g.val.val.val) (map_inv f a).symm
  letI : LocallyCompactSpace (fullM s) := (isClosed_fullM s).locallyCompactSpace
  exact { f with continuous_toFun := hf
                 continuous_invFun := f.toEquiv.continuous_symm_iff.mpr
                   (f.toMonoidHom.isOpenMap_of_sigmaCompact f.surjective hf) }

/-- Coordinates on a stable Levi preserve the determinant component. -/
structure StableProduct (s : StandardFlag m d) where
  equiv : (s.cuts.Blocks F.Carrier × fullPoints (m - s.cuts.last) d) ≃ₜ* fullM s
  entry : ∀ a h i j,
    (equiv (a,h)).val.val.val (coord m i) (coord m j) =
      s.cuts.blockAction a ((chart F _ d).symm h) (Pi.single j 1) i
  component : ∀ a h, (equiv (a,h)).val ∈ special m d ↔ h ∈ special (m - s.cuts.last) d
  reflection : (equiv (1,chart F _ d (EvenOrthogonal.epsilon _ d))).val =
    chart F m d (EvenOrthogonal.epsilon m d)

/-- The GL blocks and the smaller full orthogonal group, including a residual binary plane. -/
def stableProduct (s : StandardFlag m d) (hs : s.wing = none ∨ s.cuts.last = m) :
    StableProduct s := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  let q := m - s.cuts.last
  let e := (EvenOrthogonal.blockLevi F.Carrier m d s hs).2.choose
  have h := (EvenOrthogonal.blockLevi F.Carrier m d s hs).2.choose_spec
  let r := chart F q d
  let f := ((MulEquiv.refl (s.cuts.Blocks F.Carrier)).prodCongr r.symm).trans e
  have hf (x : Space m F.Carrier) : Continuous fun a => (f a).val.val x := by
    change Continuous fun a : s.cuts.Blocks F.Carrier × fullPoints q d =>
      (e (a.1,r.symm a.2)).val.val x
    have he : ∀ a b, (e (a,b)).val.val x = s.cuts.blockAction a b x := fun a b => h.1 a b x
    simp_rw [he]
    exact continuous_block _ _
  letI : SigmaCompactSpace (fullPoints (m - s.cuts.last) d) :=
    (isClosed_fullPoints F _ d).sigmaCompactSpace
  refine ⟨topological s f hf, ?_, ?_, ?_⟩
  · intro a b i j
    exact (chart_apply (e (a,r.symm b)).val i j).trans
      (congrFun (h.1 a (r.symm b) (Pi.single j 1)) i)
  · intro a b
    change chart F m d (e (a,r.symm b)).val ∈ special m d ↔ _
    rw [chart_special, show EvenOrthogonal.det m d (e (a,r.symm b)).val =
      EvenOrthogonal.det q d (r.symm b) from h.2.1 _ _, ← chart_special]
    exact iff_of_eq (congrArg (fun z => z ∈ special q d) (r.apply_symm_apply b))
  · change chart F m d (e (1,r.symm (r (EvenOrthogonal.epsilon q d)))).val = _
    rw [r.symm_apply_apply]
    exact congrArg (chart F m d) h.2.2

/-- A split flag with an essential wing has only GL factors. -/
structure WingProduct (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}) where
  equiv : c.finish.Blocks F.Carrier ≃ₜ* fullM (d := d) ⟨c, some r⟩
  entry : ∀ a i j, (equiv a).val.val.val (coord m i) (coord m j) =
    c.wingAction r a (Pi.single j 1) i

/-- Both choices of split terminal flag are allowed. -/
def wingProduct (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val}) (hc : c.last < m) :
    WingProduct (d := d) c r := by
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  let s : StandardFlag m d := ⟨c, some r⟩
  let e := ((EvenOrthogonal.wingLevi F.Carrier m d c r).2 hc).choose
  have he : ∀ a x, (e a).val.val x = c.wingAction r a x :=
    ((EvenOrthogonal.wingLevi F.Carrier m d c r).2 hc).choose_spec
  refine ⟨topological s e (fun x => ?_), fun a i j =>
    (chart_apply (e a).val i j).trans (congrFun (he _ _) i)⟩
  simp_rw [he]
  exact continuous_paired _ _ _ _

end FullLevi
end Langlands.Endoscopy.ClassicalTits.Even
