import Langlands.Endoscopy.Classification.LocalPrincipalRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicOrbit
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Restriction of measured rows to a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer MeasureTheory QuotientIntegration BaseChange _root_.Topology
open scoped NNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u g r b d
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}}
  {θ : MulAut G.X} {τ : MulAut M.X}

set_option maxHeartbeats 800000

private theorem chart_embedding (P : Descent G θ M τ) : IsEmbedding P.chart.i := by
  have eq : (P.chart.i : M.X → G.X) =
      (fun q : M.X × P.chart.U => (TwistedSpace.ofAut θ).right (P.chart.j q.1) q.2.val) ∘
        (fun m => (m, (1 : P.chart.U))) := by
    funext m
    change P.chart.i m = (TwistedSpace.ofAut θ).right (P.chart.j m) 1
    rw [TwistedSpace.right_one, P.inclusion]
  rw [eq]
  exact P.chart.product.isEmbedding.comp (isEmbedding_prodMkLeft _)

private theorem restrict_group (P : Descent G θ M τ) (A : Subgroup M.X) (B : Subgroup G.X)
    (h : ∀ m, P.chart.i m ∈ B ↔ m ∈ A) (hr : B ≤ P.chart.i.toMonoidHom.range) :
    ∃ e : A ≃ₜ* B, ∀ m, (e m).val = P.chart.i m.val := by
  let i : A →* B := {
    toFun := fun m => ⟨P.chart.i m.val, (h _).mpr m.property⟩
    map_one' := Subtype.ext (map_one P.chart.i)
    map_mul' := fun a b => Subtype.ext (map_mul P.chart.i a.val b.val) }
  have hi : Function.Bijective i := by
    refine ⟨fun _ _ he => Subtype.ext (P.chart.inj (congrArg Subtype.val he)), ?_⟩
    intro x
    obtain ⟨m, hm⟩ := hr x.property
    change P.chart.i m = x.val at hm
    exact ⟨⟨m, (h m).mp (hm.symm ▸ x.property)⟩, Subtype.ext hm⟩
  let e := MulEquiv.ofBijective i hi
  have hc : Continuous e.symm := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply (chart_embedding P).continuous_iff.mpr
    have he : P.chart.i ∘ Subtype.val ∘ e.symm = (Subtype.val : B → G.X) :=
      funext fun x => congrArg Subtype.val (e.apply_symm_apply x)
    rw [he]
    exact continuous_subtype_val
  exact ⟨{ toMulEquiv := e
           continuous_toFun := (P.chart.i.continuous.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := hc }, fun _ => rfl⟩

private theorem restrict_measure [SecondCountableTopology M.X]
    [M.haar.IsMulRightInvariant] {A : Subgroup M.X} {B : Subgroup G.X}
    (hA : IsClosed (A : Set M.X)) (e : A ≃ₜ* B) (μ : OrbitMeasure G.haar B) :
    ∃ ν : OrbitMeasure M.haar A, MeasurePreserving e ν.dh μ.dh := by
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : SecondCountableTopology A := IsEmbedding.subtypeVal.secondCountableTopology
  let := e.symm.isHaarMeasure_map μ.dh
  let := isMulRightInvariant_map e.symm μ.dh
  obtain ⟨ν,hν⟩ := compatibleMeasureExists A hA M.haar (Measure.map e.symm μ.dh)
  have hp : MeasurePreserving e.symm μ.dh (Measure.map e.symm μ.dh) :=
    ⟨e.symm.continuous.measurable, rfl⟩
  exact ⟨{ closed := hA, dh := μ.dh.map e.symm, ν := ν, compat := hν },
    MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv hp⟩

/-- Pull the subgroup measure back through the chart and normalize the discriminant
by the half modulus and the commutator Jacobian. -/
theorem Descent.Adapted.restrict [SecondCountableTopology M.X] [M.haar.IsMulRightInvariant]
    {P : Descent G θ M τ} {y : Orbit G θ} (hy : P.Adapted y) :
    ∃ x : Orbit M τ, P.Extends x y := by
  obtain ⟨m, hm, hr, hp, a, ha⟩ := hy
  let A := (TwistedSpace.ofAut τ).centralizer m
  let B := (TwistedSpace.ofAut θ).centralizer y.point
  have hc (l : M.X) : P.chart.i l ∈ B ↔ l ∈ A := by
    change (TwistedSpace.ofAut θ).conj (P.chart.i l) y.point = y.point ↔
      (TwistedSpace.ofAut τ).conj l m = m
    rw [hm, P.chart.conj_i, P.inclusion, P.inclusion, P.chart.inj.eq_iff]
  have hA : IsClosed (A : Set M.X) := by
    have es : (A : Set M.X) = P.chart.i ⁻¹' (B : Set G.X) := Set.ext fun l => (hc l).symm
    rw [es]
    exact y.measure.closed.preimage P.chart.i.continuous
  obtain ⟨e, he⟩ := restrict_group P A B hc hr
  obtain ⟨μ, hμ⟩ := restrict_measure (M := M) (G := G) hA e y.measure
  have hroot : 0 < (P.chart.root m : ℝ) := P.chart.positive m
  have hJac : 0 < (a : ℝ) := ha.1
  let x : Orbit M τ := {
    point := m
    measure := μ
    discriminant := y.discriminant / (P.chart.root m * (a : ℝ))
    positive := div_pos y.positive (mul_pos hroot hJac)
    integrable := weightedIntegrable (TwistedSpace.ofAut τ) m A le_rfl hp M.haar μ 1
      continuous_const }
  refine ⟨x,hm,⟨e,he,hμ⟩,a,ha,?_⟩
  have hd : y.discriminant = x.discriminant * P.chart.root m * (a : ℝ) := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_pos hroot hJac).ne').symm
  exact_mod_cast hd

/-- Choose one lift of every entry. Distinct entries must have disjoint sets of lifts. -/
theorem listOfLifts {X Y : Type*} (s : Finset Y) (R : X → Y → Prop)
    (h : ∀ y ∈ s, ∃ x, R x y)
    (hu : ∀ (y z : s) (x : X), R x y.val → R x z.val → y = z) :
    ∃ t : Finset X, ∃ e : t ≃ s, ∀ x, R x.val (e x).val := by
  classical
  choose f hf using fun y : s => h y.val y.property
  let t := Finset.univ.image f
  let i : s → t := fun y => ⟨f y, Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
  have hi : Function.Bijective i := by
    constructor
    · intro y z he
      have eq : f y = f z := congrArg Subtype.val he
      exact hu y z (f y) (hf y) (eq.symm ▸ hf z)
    · intro x
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp x.property
      exact ⟨y,Subtype.ext hy⟩
  let e := Equiv.ofBijective i hi
  refine ⟨t,e.symm,fun x => ?_⟩
  have hy : R (e (e.symm x)).val (e.symm x).val := hf _
  rwa [e.apply_symm_apply] at hy

private theorem restrict_list [SecondCountableTopology M.X] [M.haar.IsMulRightInvariant]
    (P : Descent G θ M τ) (s : Finset (Orbit G θ))
    (h : ∀ y ∈ s, P.Adapted y) (hi : Function.Injective fun y : s => y.val.point) :
    ∃ t : Finset (Orbit M τ), ∃ e : t ≃ s, ∀ x, P.Extends x.val (e x).val :=
  listOfLifts s P.Extends (fun y hy => (h y hy).restrict)
    (fun _ _ _ hy hz => hi (hy.1.trans hz.1.symm))

/-- Restrict both lists and copy the ambient factors along the source bijection. -/
theorem measuredRows : MeasuredRowsStatement.{u,g,r,b,d} := by
  classical
  intro F _ _ _ _ G H M N θ τ _ _ _ _ P Q S hs
  obtain ⟨hsinj,htinj,hs,ht,b,B,hB,hr,hp⟩ := hs
  obtain ⟨s,e,he⟩ := restrict_list P S.source hs hsinj
  obtain ⟨t,f,hf⟩ := restrict_list Q S.target ht htinj
  let δ : Orbit M τ → ℂˣ := fun x => if h : x ∈ s then S.factor (e ⟨x,h⟩).val else 1
  have hδ (x : s) : δ x.val = S.factor (e x).val := dif_pos x.property
  obtain ⟨y,hy⟩ := S.nonempty
  let R : Row M N τ := ⟨s,t,⟨_,(f.symm ⟨y,hy⟩).property⟩,δ⟩
  let b' : Bifactor F s := ⟨fun x => b.roots (e x), fun x y => b.cycles (e x) (e y)⟩
  have hrel := (Bifactor.leviBifactor b' B (fun x y => e x = y)
    (by rintro x _ rfl; exact hr _)
    (by rintro x _ rfl y _ rfl; exact hp _ _)).1
  refine ⟨R,e,f,he,hf,b',B,?_,hB,fun _ => hr _,fun _ _ => hp _ _,?_⟩
  · intro x y
    change δ x.val * (δ y.val)⁻¹ = b'.relative x y
    rw [hδ, hδ]
    exact (hB (e x) (e y)).trans (hrel x _ rfl y _ rfl).symm
  · rintro ⟨x,hx⟩
    exact ⟨⟨x,hx⟩,hδ _⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
