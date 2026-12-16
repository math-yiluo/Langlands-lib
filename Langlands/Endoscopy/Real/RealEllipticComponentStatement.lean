import Langlands.Endoscopy.Real.RealEllipticInvolutionStatement
import Langlands.LinearAlgebra.ComplexOrthogonalConnectedStatement

/-! # The neutral centralizer of a twisted sign and its ordinary torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticPlanes EllipticInvolution Langlands.QuadraticForm

namespace EllipticComponent

variable {I : Type} [Fintype I] {m : ℕ}

theorem form_comm (c : ℂ) (x y : OddSpace I) : form c x y = form c y x := by
  unfold form
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · ring

theorem form_add (c : ℂ) (x y z : OddSpace I) :
    form c (x + y) z = form c x z + form c y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add]
  simp only [Finset.sum_add_distrib]
  ring

theorem form_smul (c a : ℂ) (x y : OddSpace I) : form c (a • x) y = a • form c x y := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]
  ring

def bilinear (I : Type) [Fintype I] (c : ℂ) : LinearMap.BilinForm ℂ (OddSpace I) :=
  LinearMap.mk₂ ℂ (form c) (form_add c) (form_smul c)
    (fun x y z => by rw [form_comm, form_add, form_comm c y, form_comm c z])
    (fun a x y => by rw [form_comm, form_smul, form_comm c y])

def quadratic (I : Type) [Fintype I] (c : ℂ) : QuadraticForm ℂ (OddSpace I) :=
  (bilinear I c).toQuadraticMap

theorem polar (c : ℂ) (x y : OddSpace I) :
    (quadratic I c).polarBilin x y = 2 * form c x y := by
  rw [quadratic, QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap]
  change form c x y + form c y x = _
  rw [form_comm c y, two_mul]

theorem separating {c : ℂ} (hc : c ≠ 0) (x : OddSpace I) (h : ∀ y, form c x y = 0) : x = 0 := by
  classical
  refine Prod.ext (funext fun i => Prod.ext ?_ ?_) ?_
  · simpa [form, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd, mul_ite] using h (Pi.single i (0, 1), 0)
  · simpa [form, Pi.single_apply, apply_ite Prod.fst, apply_ite Prod.snd, mul_ite] using h (Pi.single i (1, 0), 0)
  · simpa [form, hc] using h (0, 1)

theorem regular (I : Type) [Fintype I] {c : ℂ} (hc : c ≠ 0) :
    (quadratic I c).polarBilin.Nondegenerate := by
  constructor
  · intro x h
    apply separating hc x
    intro y
    simpa [-QuadraticMap.polarBilin_apply_apply, polar] using h y
  · intro y h
    apply separating hc y
    intro x
    rw [form_comm]
    simpa [-QuadraticMap.polarBilin_apply_apply, polar] using h x

theorem preserves_iff (c : ℂ) (g : OddSpace I ≃ₗ[ℂ] OddSpace I) :
    g ∈ isometries (form c) ↔ ∀ x, quadratic I c (g x) = quadratic I c x := by
  constructor
  · intro h x; exact h x x
  · intro h x y
    have h' : (quadratic I c).polarBilin (g x) (g y) = (quadratic I c).polarBilin x y := by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h]
    simpa [-QuadraticMap.polarBilin_apply_apply, polar] using h'

/-- Use the usual pointwise topology on the centralizer. -/
def elements (r : PairSigns m) : Set (Pairs m → Pairs m) :=
  Set.range (fun g : centralizer r => fun x => g.val x)

def neutral (r : PairSigns m) := connectedComponentIn (elements r) id

abbrev plusQ (r : PairSigns m) := quadratic (Pos r) (sign r none)
abbrev minusQ (r : PairSigns m) := quadratic (NegIdx r) (-sign r none)

/-- Orthogonal sum in the eigenbasis, transported to the original coordinates. -/
def combine (r : PairSigns m)
    (f : (OddSpace (Pos r) → OddSpace (Pos r)) × (OddSpace (NegIdx r) → OddSpace (NegIdx r)))
    (x : Pairs m) :=
  (decompose r).symm (f.1 (decompose r x).1, f.2 (decompose r x).2)

theorem continuous_combine (r : PairSigns m) : Continuous (combine r) := by
  refine continuous_pi fun x => ?_
  exact (decompose r).symm.continuous_of_finiteDimensional.comp
    (((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd))

def restrictPlus (r : PairSigns m) (f : Pairs m → Pairs m) (x : OddSpace (Pos r)) :=
  (decompose r (f ((decompose r).symm (x, 0)))).1

def restrictMinus (r : PairSigns m) (f : Pairs m → Pairs m) (x : OddSpace (NegIdx r)) :=
  (decompose r (f ((decompose r).symm (0, x)))).2

theorem continuous_plus (r : PairSigns m) : Continuous (restrictPlus r) := by
  refine continuous_pi fun x => ?_
  exact continuous_fst.comp ((decompose r).continuous_of_finiteDimensional.comp (continuous_apply _))

theorem continuous_minus (r : PairSigns m) : Continuous (restrictMinus r) := by
  refine continuous_pi fun x => ?_
  exact continuous_snd.comp ((decompose r).continuous_of_finiteDimensional.comp (continuous_apply _))

theorem combine_id (r : PairSigns m) : combine r (id, id) = id :=
  funext fun x => (decompose r).symm_apply_apply x

theorem restrict_combine (r : PairSigns m) (f : OddSpace (Pos r) → OddSpace (Pos r))
    (g : OddSpace (NegIdx r) → OddSpace (NegIdx r)) :
    restrictPlus r (combine r (f,g)) = f ∧ restrictMinus r (combine r (f,g)) = g := by
  constructor <;> funext x <;> simp [restrictPlus, restrictMinus, combine]

/-- The component comparison only requires bounds on the full centralizer:
all pairs of proper actions belong, and every element acts by a pair of isometries. -/
theorem bounds (hi : RealEllipticInvolutionStatement) (r : PairSigns m) :
    (combine r '' (properActions (plusQ r) ×ˢ properActions (minusQ r))) ⊆ elements r ∧
    elements r ⊆ combine r '' (actions (plusQ r) ×ˢ actions (minusQ r)) := by
  obtain ⟨e, he⟩ := hi m r
  have h (g : blocks r) : combine r (g.val.1.val, g.val.2.val) = (e g).val := by
    funext x
    apply (decompose r).injective
    rw [he, combine, LinearEquiv.apply_symm_apply]
  constructor
  · rintro _ ⟨⟨f,g⟩, ⟨⟨⟨a,ha⟩,rfl⟩, ⟨⟨b,hb⟩,rfl⟩⟩,rfl⟩
    let u : plus r := ⟨a.toLinearEquiv, (preserves_iff _ _).mpr a.map_app⟩
    let v : minus r := ⟨b.toLinearEquiv, (preserves_iff _ _).mpr b.map_app⟩
    have huv : (u,v) ∈ blocks r := by
      change LinearEquiv.det a.toLinearEquiv * LinearEquiv.det b.toLinearEquiv = 1
      apply Units.ext
      rw [Units.val_mul, LinearEquiv.coe_det, LinearEquiv.coe_det, ha, hb, one_mul, Units.val_one]
    exact ⟨e ⟨(u,v),huv⟩, (h ⟨(u,v),huv⟩).symm⟩
  · rintro _ ⟨g,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective g
    refine ⟨(z.val.1.val, z.val.2.val), ⟨?_, ?_⟩, h z⟩
    · exact ⟨⟨z.val.1.val, (preserves_iff _ _).mp z.val.1.property⟩,rfl⟩
    · exact ⟨⟨z.val.2.val, (preserves_iff _ _).mp z.val.2.property⟩,rfl⟩

/-- Identify the identity component as the product of the two special orthogonal groups. -/
theorem component_eq (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (r : PairSigns m) :
    neutral r = combine r '' (properActions (plusQ r) ×ˢ properActions (minusQ r)) := by
  obtain ⟨h₁,h₂⟩ := bounds hi r
  have hp := hc _ (plusQ r) (regular _ (sign_ne_zero r none))
  have hn := hc _ (minusQ r) (regular _ (neg_ne_zero.mpr (sign_ne_zero r none)))
  have hpid : id ∈ actions (plusQ r) := ⟨QuadraticMap.IsometryEquiv.refl _,rfl⟩
  have hnid : id ∈ actions (minusQ r) := ⟨QuadraticMap.IsometryEquiv.refl _,rfl⟩
  rw [← hp, ← hn] at h₁ ⊢
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨⟨a,b⟩,_,rfl⟩ := h₂ (connectedComponentIn_subset _ _ hf)
    have hplus : Set.MapsTo (restrictPlus r) (elements r) (actions (plusQ r)) := by
      intro g hg
      obtain ⟨⟨u,v⟩,h,rfl⟩ := h₂ hg
      rw [(restrict_combine r u v).1]
      exact h.1
    have hminus : Set.MapsTo (restrictMinus r) (elements r) (actions (minusQ r)) := by
      intro g hg
      obtain ⟨⟨u,v⟩,h,rfl⟩ := h₂ hg
      rw [(restrict_combine r u v).2]
      exact h.2
    have idmem : id ∈ elements r := ⟨1, rfl⟩
    have hpi := connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp hplus)
      ((continuous_plus r).continuousOn.mapsTo_connectedComponentIn idmem hf)
    have hni := connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp hminus)
      ((continuous_minus r).continuousOn.mapsTo_connectedComponentIn idmem hf)
    have hid := restrict_combine r id id
    rw [combine_id] at hid
    rw [hid.1, (restrict_combine r a b).1] at hpi
    rw [hid.2, (restrict_combine r a b).2] at hni
    exact ⟨(a,b),⟨hpi,hni⟩,rfl⟩
  · apply IsPreconnected.subset_connectedComponentIn _ _ h₁
    · exact (isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn).image _
        (continuous_combine r).continuousOn
    · exact ⟨(id,id), ⟨mem_connectedComponentIn hpid,mem_connectedComponentIn hnid⟩,combine_id r⟩

/-- The diagonal action on an odd space fixes its last line. -/
def diagonalAction {J : Type} (a : J → ℂˣ) (x : OddSpace J) : OddSpace J :=
  (fun i => pairScale (a i) (x.1 i), x.2)

end EllipticComponent

open EllipticComponent EllipticCohomology

/-- The centralizer of the diagonal torus inside an odd special orthogonal group. -/
def RealEllipticComponentStatement : Prop :=
  ∀ (I : Type) [Fintype I] (c : ℂ), c ≠ 0 →
    {f ∈ properActions (quadratic I c) | ∀ a : I → ℂˣ, Function.Commute f (diagonalAction a)} =
      Set.range (diagonalAction (J := I))


namespace EllipticComponent

variable {m : ℕ}

def includeOrdinary (a : Fin m → ℂˣ) : Points m
  | none => 1
  | some i => a i

def ordinary (a : Fin m → ℂˣ) (x : Pairs m) : Pairs m := scale (includeOrdinary a) x

def partition (r : PairSigns m) : (Fin m → ℂˣ) ≃ (Pos r → ℂˣ) × (NegIdx r → ℂˣ) where
  toFun a := (fun i => a i.val, fun j => a j.val)
  invFun b i := if h : r (some i) = 1 then b.1 ⟨i,h⟩ else b.2 ⟨i,h⟩
  left_inv a := by funext i; dsimp only; split <;> rfl
  right_inv b := by
    apply Prod.ext
    · funext i; dsimp; rw [dite_eq_left i.property]
    · funext i; dsimp; rw [dite_eq_right i.property]

theorem combine_ordinary (r : PairSigns m) (a : Fin m → ℂˣ) :
    combine r (diagonalAction (partition r a).1, diagonalAction (partition r a).2) = ordinary a := by
  funext x
  apply (decompose r).injective
  rw [combine, LinearEquiv.apply_symm_apply]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
    simp [diagonalAction, ordinary, decompose, scale, pairScale, includeOrdinary]

theorem combine_commute (r : PairSigns m) (f : OddSpace (Pos r) → OddSpace (Pos r))
    (g : OddSpace (NegIdx r) → OddSpace (NegIdx r)) :
    (∀ a, Function.Commute (combine r (f,g)) (ordinary a)) ↔
    (∀ u, Function.Commute f (diagonalAction u)) ∧ (∀ v, Function.Commute g (diagonalAction v)) := by
  have h (u : Pos r → ℂˣ) (v : NegIdx r → ℂˣ) :
      Function.Commute (combine r (f,g)) (ordinary ((partition r).symm (u,v))) ↔
      Function.Commute f (diagonalAction u) ∧ Function.Commute g (diagonalAction v) := by
    rw [← combine_ordinary r, Equiv.apply_symm_apply]
    have hh (x : Pairs m) :
        combine r (f,g) (combine r (diagonalAction u, diagonalAction v) x) =
        combine r (diagonalAction u, diagonalAction v) (combine r (f,g) x) ↔
        f (diagonalAction u (decompose r x).1) = diagonalAction u (f (decompose r x).1) ∧
        g (diagonalAction v (decompose r x).2) = diagonalAction v (g (decompose r x).2) := by
      simp [combine, Prod.ext_iff]
    constructor
    · intro he
      constructor
      · intro x
        simpa using ((hh _).mp (he ((decompose r).symm (x,0)))).1
      · intro y
        simpa using ((hh _).mp (he ((decompose r).symm (0,y)))).2
    · rintro ⟨hf,hg⟩ x
      exact (hh x).mpr ⟨hf _,hg _⟩
  constructor
  · intro he
    exact ⟨fun u => ((h u 1).mp (he _)).1, fun v => ((h 1 v).mp (he _)).2⟩
  · rintro ⟨hf,hg⟩ a
    obtain ⟨⟨u,v⟩, rfl⟩ := (partition r).symm.surjective a
    exact (h u v).mpr ⟨hf u, hg v⟩

/-- The ordinary torus is self-centralizing in the neutral centralizer of the twist. -/
theorem torus_centralizer (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (ht : RealEllipticComponentStatement)
    (r : PairSigns m) :
    {f ∈ neutral r | ∀ a, Function.Commute f (ordinary a)} = Set.range (ordinary (m := m)) := by
  rw [component_eq hi hc]
  have hp := ht (Pos r) _ (sign_ne_zero r none)
  have hn := ht (NegIdx r) _ (neg_ne_zero.mpr (sign_ne_zero r none))
  ext f
  constructor
  · rintro ⟨⟨⟨g,k⟩,h,rfl⟩,hfk⟩
    obtain ⟨hg,hk⟩ := (combine_commute r g k).mp hfk
    obtain ⟨u,rfl⟩ := Set.ext_iff.mp hp g |>.mp ⟨h.1,hg⟩
    obtain ⟨v,rfl⟩ := Set.ext_iff.mp hn k |>.mp ⟨h.2,hk⟩
    refine ⟨(partition r).symm (u,v),?_⟩
    rw [← combine_ordinary r, Equiv.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    obtain ⟨hg,hg'⟩ := (Set.ext_iff.mp hp _).mpr ⟨(partition r a).1,rfl⟩
    obtain ⟨hk,hk'⟩ := (Set.ext_iff.mp hn _).mpr ⟨(partition r a).2,rfl⟩
    rw [← combine_ordinary r a]
    exact ⟨⟨_,⟨hg,hk⟩,rfl⟩,(combine_commute _ _ _).mpr ⟨hg',hk'⟩⟩

theorem scale_mem_iff (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (ht : RealEllipticComponentStatement)
    (r : PairSigns m) (t : Points m) : (fun x => scale t x) ∈ neutral r ↔ t none = 1 := by
  have he := Set.ext_iff.mp (torus_centralizer hi hc ht r) (fun x => scale t x)
  constructor
  · intro h
    have comm (a : Fin m → ℂˣ) : Function.Commute (fun x => scale t x) (ordinary a) := by
      intro x
      simp only [ordinary, ← scale_mul, mul_comm t]
    obtain ⟨a,ha⟩ := he.mp ⟨h,comm⟩
    apply Units.ext
    simpa [ordinary, includeOrdinary, scale, pairScale] using
      congrArg (fun f : Pairs m → Pairs m => (f (fun _ => (1,1)) none).1) ha.symm
  · intro h
    have hh : includeOrdinary (fun i => t (some i)) = t := by
      funext i; cases i with
      | none => exact h.symm
      | some i => rfl
    exact (he.mpr ⟨fun i => t (some i), by funext x; rw [ordinary, hh]⟩).1

end EllipticComponent

end Langlands.Endoscopy.Real
