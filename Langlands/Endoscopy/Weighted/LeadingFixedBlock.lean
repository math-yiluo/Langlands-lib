import Langlands.Endoscopy.Weighted.LeadingFaceSum
import Langlands.Endoscopy.Weighted.LeadingBlock

/-! # Combining leading blocks with a fixed centralizer test -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart S P}

namespace Inherited.Centralized

variable {Y : Inherited t S W v₀ e P} {Z : ToralPoint D (AlgebraicClosure k)}
  {o : Y.LeadingInput d Z} {u : Transport T k} {w₀ w : ToralPoint D ℚ}
  {H : Centralized o u w₀} {JH : Residual u w} {ψ : u.grade w d → ℂ}
  {hw : u.Admissible w d} {hf : Finite (u.grade w d)}

private def LowerValue (H : Centralized o u w₀) (a : Correction u (S ∩ T)) (z : ℂ) : Prop :=
  ∃ (L : H.H.Lower a)
    (hl : stabilizer (rationalPoints L.L.G) (Lie.targetMapLinear L.j F H.y) ≤
      (rationalPoints.map L.j).range)
    (m : OrbitMeasure L.base.model (Lie.targetMapLinear L.j F H.y)),
    z = a.coefficient * L.value H.y hl m

private theorem eval_iff (D₀ : H.H.At JH) {c z : ℂ} {m : ℕ}
    {a : Fin m → Correction u (S ∩ T)}
    {ha : ∀ j, (a j).transport.Admissible (a j).position (a j).depth} :
    H.Evaluates ⟨w,d,hw,hf,ψ,c,m,a,ha⟩ z ↔
    ∃ y : Fin m → ℂ, (∀ j, H.LowerValue (a j) (y j)) ∧
      z = c * D₀.value H.y H.stabilizes H.measure ψ + ∑ j, y j := by
  constructor
  · rintro ⟨h,L,hL,ν,rfl⟩
    exact ⟨_, fun j => ⟨L j, hL j, ν j, rfl⟩, rfl⟩
  · rintro ⟨y,hy,rfl⟩
    unfold LowerValue at hy
    choose L hL ν he using hy
    refine ⟨D₀.compact.range_eq d, L, hL, ν, ?_⟩
    simp_rw [he]
    rfl

private theorem eval_add (D₀ : H.H.At JH) {c c' z z' : ℂ} {m n : ℕ}
    {a : Fin m → Correction u (S ∩ T)} {a' : Fin n → Correction u (S ∩ T)}
    {ha : ∀ j, (a j).transport.Admissible (a j).position (a j).depth}
    {ha' : ∀ j, (a' j).transport.Admissible (a' j).position (a' j).depth}
    (hz : H.Evaluates ⟨w,d,hw,hf,ψ,c,m,a,ha⟩ z)
    (hz' : H.Evaluates ⟨w,d,hw,hf,ψ,c',n,a',ha'⟩ z')
    (h : ∀ j, (Fin.append a a' j).transport.Admissible
      (Fin.append a a' j).position (Fin.append a a' j).depth) :
    H.Evaluates ⟨w,d,hw,hf,ψ,c+c',m+n,Fin.append a a',h⟩ (z+z') := by
  obtain ⟨y,hy,rfl⟩ := (eval_iff D₀).mp hz
  obtain ⟨y',hy',rfl⟩ := (eval_iff D₀).mp hz'
  refine (eval_iff D₀).mpr ⟨Fin.append y y', ?_, ?_⟩
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using And.intro hy hy'
  · rw [Fin.sum_univ_add, add_mul]
    simp only [Fin.append_left, Fin.append_right]
    ring

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}
  {o' : Y'.LeadingInput d Z} {H' : Centralized o' u w₀}

/-- Both scalars are evaluated by the same block with leading test `ψ`.
Only the coefficient and finite list of proper Levi corrections vary. -/
def CommonAt (H : Centralized o u w₀) (H' : Centralized o' u w₀)
    (hw : u.Admissible w d) (hf : Finite (u.grade w d)) (ψ : u.grade w d → ℂ) (z z' : ℂ) : Prop :=
  ∃ (c : ℂ) (m : ℕ) (a : Fin m → Correction u (S ∩ T))
    (ha : ∀ j, (a j).transport.Admissible (a j).position (a j).depth),
    H.Evaluates ⟨w,d,hw,hf,ψ,c,m,a,ha⟩ z ∧ H'.Evaluates ⟨w,d,hw,hf,ψ,c,m,a,ha⟩ z'

namespace CommonAt

variable (D₀ : H.H.At JH) (D₀' : H'.H.At JH)

include D₀ D₀' in
theorem zero : H.CommonAt H' hw hf ψ 0 0 := by
  refine ⟨0, 0, Fin.elim0, fun j => Fin.elim0 j, (eval_iff D₀).mpr ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩,
    (eval_iff D₀').mpr ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩⟩ <;> simp

include D₀ D₀' in
theorem add {z z' y y' : ℂ} (hz : H.CommonAt H' hw hf ψ z z') (hy : H.CommonAt H' hw hf ψ y y') :
    H.CommonAt H' hw hf ψ (z+y) (z'+y') := by
  obtain ⟨c,m,a,ha,hz,hz'⟩ := hz
  obtain ⟨b,n,r,hr,hy,hy'⟩ := hy
  have h : ∀ j, (Fin.append a r j).transport.Admissible
      (Fin.append a r j).position (Fin.append a r j).depth := by
    let adm := fun a : Correction u (S ∩ T) => a.transport.Admissible a.position a.depth
    change ∀ j, adm (Fin.append a r j)
    rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right] using And.intro ha hr
  exact ⟨c+b, m+n, Fin.append a r, h, eval_add D₀ hz hy h, eval_add D₀' hz' hy' h⟩

theorem mul {z z' : ℂ} (hz : H.CommonAt H' hw hf ψ z z') (c : ℝ) :
    H.CommonAt H' hw hf ψ (c*z) (c*z') := by
  obtain ⟨b,m,a,ha,hz,hz'⟩ := hz
  refine ⟨c*b, m, fun j => { a j with coefficient := c * (a j).coefficient }, ha, ?_, ?_⟩
  · rw [← Complex.real_smul]
    exact hz.scale c
  · rw [← Complex.real_smul]
    exact hz'.scale c

include D₀ D₀' in
theorem sum {ι₀ : Type*} (r : Finset ι₀) {z z' : ι₀ → ℂ}
    (h : ∀ i ∈ r, H.CommonAt H' hw hf ψ (z i) (z' i)) :
    H.CommonAt H' hw hf ψ (∑ i ∈ r, z i) (∑ i ∈ r, z' i) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (hw := hw) (hf := hf) (ψ := ψ) D₀ D₀'
  | @insert a r ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add D₀ D₀' (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

open Classical
include D₀ D₀' in
/-- Sum both expansions over the very same faces and Levi spaces. -/
theorem sumFaces (f : LeadingFan t S u e)
    {z z' : ∀ Q ∈ faces f.r f.b, ∀ L, dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0 → ℂ}
    (h : ∀ Q hQ L hd, H.CommonAt H' hw hf ψ (z Q hQ L hd) (z' Q hQ L hd)) :
    H.CommonAt H' hw hf ψ (f.sumFaces z) (f.sumFaces z') := by
  unfold LeadingFan.sumFaces
  apply sum D₀ D₀'
  intro Q _
  apply sum D₀ D₀'
  intro L _
  split_ifs with hd
  · exact zero D₀ D₀'
  · exact (h Q Q.property L hd).mul _

theorem exists_block {z z' : ℂ} (hz : H.CommonAt H' hw hf ψ z z') :
    ∃ a : LeadingBlock u (S ∩ T), H.Evaluates a z ∧ H'.Evaluates a z' := by
  obtain ⟨c,m,a,ha,h⟩ := hz
  exact ⟨⟨w,d,hw,hf,ψ,c,m,a,ha⟩, h⟩

end CommonAt
end Inherited.Centralized
end Langlands.Endoscopy.Weighted.Facet
