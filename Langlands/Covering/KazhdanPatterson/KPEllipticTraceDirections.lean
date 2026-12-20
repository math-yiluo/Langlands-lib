import Langlands.Representation.AffineGeneric.Genericity
import Langlands.Representation.Induction.CharacterVanishing
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes
import Langlands.Group.GL.PrincipalLevelDominance
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-! # Uniform trace directions for conjugates of unipotent radicals -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson
open GeneralLinear JacquetLanglands Filter _root_.Topology ValuativeRel
open scoped Classical
namespace EllipticTrace
variable {F : Type} [Field F] {m : ℕ}
local notation "G" => GeneralLinear (m+1) F
local notation "M" => Matrix (Fin (m+1)) (Fin (m+1)) F
local notation "I" => Fin (m+1)

/-- A direction in the conjugate of a standard unipotent radical. -/
def Direction (B : BlockShape (m+1)) (x : G) (X : M) : Prop :=
  ∀ t : F, ∃ u ∈ B.unipotentSubgroup F, (x * u * x⁻¹).val = 1 + t • X

private theorem elementary (B : BlockShape (m+1)) (x : G) {i j : I}
    (hij : Geometric.blockIndex B j < Geometric.blockIndex B i) (a : F) :
    Direction B x (x.val * Matrix.single j i a * (x⁻¹).val) := by
  have hne : j ≠ i := fun h => hij.ne (congrArg (Geometric.blockIndex B) h)
  intro t
  let u := Matrix.GeneralLinearGroup.transvection j i hne (t*a)
  have he : u.val = 1 + Matrix.single j i (t*a) := rfl
  refine ⟨u,?_,?_⟩
  · rw [Aubert.mem_unipotentSubgroup_iff_blockIndex]
    intro b c hbc
    rw [he, Matrix.add_apply, Matrix.single_apply_of_ne, add_zero, Matrix.one_apply]
    rintro ⟨rfl,rfl⟩
    exact hij.not_ge hbc
  · rw [Units.val_mul,Units.val_mul,he,mul_add,mul_one,add_mul,← Units.val_mul,
      mul_inv_cancel,Units.val_one,← smul_eq_mul t a,← Matrix.smul_single,
      mul_smul_comm,smul_mul_assoc]

private theorem pairing (q x : G) (i j : I) (a : F) :
    Matrix.trace (q.val * (x.val * Matrix.single j i a * (x⁻¹).val)) =
      a * (x⁻¹ * q * x) i j := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm, Matrix.trace_single_mul]
  rw [← Matrix.mul_assoc]; rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem uniform_compact (q : G) (hq : IsRegularElliptic q) (B : BlockShape (m+1))
    (hB : 2 ≤ B.length) {U : Set M} (hU : U ∈ 𝓝 0) {T : Set G} (hT : IsCompact T) :
    ∀ᶠ z : F in 𝓝 0, ∀ x ∈ T, ∃ X ∈ U, Matrix.trace (q.val * X) = z ∧ Direction B x X := by
  let W := {p : F × G | ∃ X ∈ U, Matrix.trace (q.val * X) = p.1 ∧ Direction B p.2 X}
  have hw : W ∈ (𝓝 (0 : F)) ×ˢ 𝓝ˢ T := by
    apply hT.mem_prod_nhdsSet_of_forall
    intro x _
    have hp : x⁻¹ * q * x ∉ B.parabolic F := by
      simpa only [inv_inv] using hq.conjugate_not_mem_parabolic B hB x⁻¹
    rw [Geometric.mem_parabolic_iff_blockIndex] at hp
    push Not at hp
    obtain ⟨i,j,hij,hn⟩ := hp
    let c := fun y : G => (y⁻¹ * q * y) i j
    have hc : Continuous c := by unfold c; fun_prop
    let a := fun p : F × G => p.1 / c p.2
    let X := fun p : F × G => p.2.val * (a p • Matrix.single j i (1 : F)) * (p.2⁻¹).val
    have ha : ContinuousAt a (0,x) := continuousAt_fst.div (hc.comp continuous_snd).continuousAt hn
    have hX : ContinuousAt X (0,x) := by unfold X; fun_prop
    have h0 : X (0,x) = 0 := by simp [X,a]
    rw [← nhds_prod_eq]
    filter_upwards [hX.tendsto (h0.symm ▸ hU : U ∈ 𝓝 (X (0,x))),
      (hc.comp continuous_snd).continuousAt.eventually_ne (show c x ≠ 0 from hn)] with p hpu hpn
    refine ⟨X p,hpu,?_,?_⟩
    · simp only [X,Matrix.smul_single,smul_eq_mul,mul_one,pairing]
      exact div_mul_cancel₀ _ hpn
    · simp only [X,Matrix.smul_single,smul_eq_mul,mul_one]
      exact elementary B p.2 hij _
  obtain ⟨V,hV,A,hA,hs⟩ := mem_prod_iff.mp hw
  exact Filter.eventually_of_mem hV fun z hz x hx => hs (Set.mk_mem_prod hz (subset_of_mem_nhdsSet hA hx))

end EllipticTrace
open EllipticTrace

def KPEllipticTraceDirectionsStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) (q : GeneralLinear (m+1) F), IsRegularElliptic q →
    ∀ U ∈ 𝓝 (0 : Matrix (Fin (m+1)) (Fin (m+1)) F), ∀ᶠ z : F in 𝓝 0,
      ∀ B : BlockShape (m+1), 2 ≤ B.length → ∀ x : GeneralLinear (m+1) F,
        ∃ X ∈ U, Matrix.trace (q.val * X) = z ∧ Direction B x X

theorem kpEllipticTraceDirections : KPEllipticTraceDirectionsStatement := by
  intro F _ _ _ _ m q hq U hU
  rw [Filter.eventually_all]
  intro B
  by_cases hB : 2 ≤ B.length
  · have hK : IsCompact (Conductor.integralSubgroup (valuation F).integer m : Set (GeneralLinear (m+1) F)) :=
      isCompact_integralRange F (m+1)
    filter_upwards [EllipticTrace.uniform_compact q hq B hB hU hK] with z hz
    intro _ x
    obtain ⟨b,hb,k,hk,hx⟩ := Iwasawa.exists_upperTriangular_mul (valuation F) x⁻¹
    obtain ⟨X,hX,ht,hd⟩ := hz k⁻¹ (inv_mem hk)
    refine ⟨X,hX,ht,fun t => ?_⟩
    obtain ⟨u,hu,he⟩ := hd t
    have hp : b ∈ B.parabolic F := AffineGeneric.upperTriangular_mem_parabolic B (fun _ _ h => hb h)
    refine ⟨_,B.conj_mem_unipotentSubgroup hp hu,?_⟩
    have hx' : x = k⁻¹ * b⁻¹ := by rw [← mul_inv_rev,← hx,inv_inv]
    rw [hx',show k⁻¹ * b⁻¹ * (b * u * b⁻¹) * (k⁻¹ * b⁻¹)⁻¹ = k⁻¹ * u * (k⁻¹)⁻¹ by group]
    exact he
  · exact Filter.Eventually.of_forall fun _ h => False.elim (hB h)

end Langlands.KazhdanPatterson
