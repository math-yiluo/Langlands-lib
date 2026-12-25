import Langlands.Endoscopy.Archimedean.EllipticCoordinates
import Langlands.Endoscopy.Archimedean.EllipticTwistSeparationProof
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Elliptic Paley–Wiener coordinates on the twists of normalized lifts -/

noncomputable section
open Langlands.RealReductive Filter Topology
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

namespace PW

/-- An entire function is determined on the imaginary axis in any dimension. -/
theorem entire_ext_imaginary {n : ℕ} {f g : Parameter n → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : imaginary n, f t = g t) : f = g := by
  funext w
  let l : ℂ → Parameter n := fun z => w + (z - 1) • realPart w
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun r : ℝ => (r : ℂ) * Complex.I) := by fun_prop
      simpa using hc.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ)
        |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  have e : f ∘ l = g ∘ l := by
    apply (hf.comp hl).differentiableOn.analyticOnNhd isOpen_univ
      |>.eq_of_frequently_eq ((hg.comp hl).differentiableOn.analyticOnNhd isOpen_univ)
        (z₀ := 0)
    apply ht.frequently
    refine (Eventually.of_forall fun r => ?_).frequently
    refine h ⟨l (r * Complex.I), ?_⟩
    intro j
    simp [l, realPart, Complex.mul_re]
  simpa [l] using congrFun e 1

end PW

namespace EllipticSection

open NormalizerLift

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v}
  {P₀ : ParabolicPair R} {B : TwistedSpace G X} {ω : G →* ℂ} {I : Type k}
  (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
  (size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0) {n : ℕ} {H : Height B n}

theorem exists_section (P₀ : ParabolicPair R) (B : TwistedSpace G X) (ω : G →* ℂ) :
    ∃ I : Type (max u v (w+1)), Nonempty (EllipticSection.{u,v,w,d} P₀ B ω I) := by
  let S : Setoid (EllipticZero.{u,v,w,d} P₀ B ω) :=
    { r := fun p q => ∃ a, p.val.Conjugate (q.val.phase a)
      iseqv := by
        constructor
        · intro p
          exact ⟨1, by rw [phase_one]; exact .refl _⟩
        · rintro p q ⟨a,h⟩
          exact ⟨a⁻¹, by simpa only [phase_mul, mul_inv_cancel, phase_one] using h.symm.phase a⁻¹⟩
        · rintro p q r ⟨a,h⟩ ⟨b,k⟩
          exact ⟨b * a, by simpa only [phase_mul] using h.trans (k.phase a)⟩ }
  refine ⟨Quotient S, ⟨⟨Quotient.out, ?_, ?_⟩⟩⟩
  · intro p
    exact ⟨Quotient.mk S p, S.symm (Quotient.mk_out (s := S) p)⟩
  · intro i j a h
    exact i.out_eq.symm.trans ((Quotient.sound (s := S) (a := i.out) (b := j.out)
      ⟨a, h⟩).trans j.out_eq)

theorem unique_rep {i j : I} {a b : Circle}
    (h : ((s.rep i).val.phase a).Conjugate ((s.rep j).val.phase b)) :
    i = j ∧ a = b := by
  have e : i = j := s.separates i j (b * a⁻¹) (by
    simpa only [phase_mul, mul_inv_cancel, phase_one] using h.phase a⁻¹)
  subst j
  exact ⟨rfl, (s.rep i).property.1.2.1.eq_phase a b h (.refl _)⟩

theorem differentiable_row (F : (s.data size n).Space) (i : I) :
    Differentiable ℂ ((s.data size n).read F i) := by
  obtain ⟨r, hr⟩ := (show ∃ r, (s.data size n).read F ∈ (s.data size n).stage r from F.2)
  exact hr.1 i

variable {s size} {φ : Values.{u,v,w,d} P₀ B ω n} {F F' : (s.data size n).Space}

theorem Matches.at_rep (h : s.Matches size φ F) (i : I) (z : PW.imaginary n) :
    φ (s.rep i) 1 z = (s.data size n).read F i z.val := by
  simpa using h (s.rep i) i 1 (by rw [phase_one]; exact .refl _) 1 z

theorem Matches.unique (h : s.Matches size φ F) (h' : s.Matches size φ F') : F = F' := by
  apply Subtype.ext
  funext i
  apply PW.entire_ext_imaginary (s.differentiable_row size F i) (s.differentiable_row size F' i)
  exact fun z => (h.at_rep i z).symm.trans (h'.at_rep i z)

theorem Matches.conditions (h : s.Matches size φ F) (hh : H.SplitCoordinates R) :
    s.Conditions size H φ := by
  refine ⟨?_, ?_, ?_, F, h.at_rep⟩
  · intro p q a b z t hc
    obtain ⟨i, c, hp⟩ := s.covers p
    obtain ⟨j, d, hq⟩ := s.covers q
    obtain ⟨rfl, he⟩ := ((ellipticTwistSeparation P₀ H hh p.val q.val p.2 q.2 a b z t).1.mp hc)
    have e := (hp.phase a).symm.trans (he.trans (hq.phase b))
    rw [phase_mul, phase_mul] at e
    obtain ⟨rfl, e'⟩ := s.unique_rep e
    rw [h p i c hp a z, h q i d hq b z, e']
  · intro p a z
    obtain ⟨i, b, hp⟩ := s.covers p
    rw [h p i b hp a z, h p i b hp 1 z, mul_one, Circle.coe_mul]
    ring
  · intro p a z
    obtain ⟨i, b, hp⟩ := s.covers p
    refine ⟨fun w => ((b * a : Circle) : ℂ) * (s.data size n).read F i (z.val + w),
      ?_, fun t => h p i b hp a (z + t)⟩
    exact (differentiable_const _).mul ((s.differentiable_row size F i).comp
      ((differentiable_const _).add differentiable_id))

theorem conditions_iff (hh : H.SplitCoordinates R) :
    s.Conditions size H φ ↔ ∃! F, s.Matches size φ F := by
  constructor
  · rintro ⟨hc, ha, _, F, hF⟩
    have h : s.Matches size φ F := by
      intro p i b hp a z
      have e := hp.phase a
      rw [phase_mul] at e
      have he := (ellipticTwistSeparation P₀ H hh p.val (s.rep i).val p.2
        (s.rep i).2 a (b * a) z z).1.mpr ⟨rfl, e⟩
      rw [hc p (s.rep i) a (b * a) z z he, ha, hF]
    exact ⟨F, h, fun _ h' => h'.unique h⟩
  · rintro ⟨F, h, _⟩
    exact h.conditions hh

theorem Matches.values_eq {ψ : Values.{u,v,w,d} P₀ B ω n}
    (h : s.Matches size φ F) (h' : s.Matches size ψ F) : φ = ψ := by
  funext p a z
  obtain ⟨i,b,hp⟩ := s.covers p
  rw [h p i b hp a z, h' p i b hp a z]

theorem graph_ext {x y : s.graph size n} (e : x.val.1 = y.val.1) : x = y := by
  apply Subtype.ext
  apply Prod.ext e
  have hx : s.Matches size x.val.2 x.val.1 := x.property
  rw [e] at hx
  exact hx.values_eq y.property

theorem hasCoordinates (s : EllipticSection.{u,v,w,d,k} P₀ B ω I)
    (size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0) (n : ℕ) :
    s.HasCoordinates size n := by
  choose i b hb using s.covers
  let L : (s.data size n).Space → Values.{u,v,w,d} P₀ B ω n :=
    fun F p a z => ((b p * a : Circle) : ℂ) * (s.data size n).read F (i p) z.val
  have hL : ∀ F, s.Matches size (L F) F := by
    intro F p j c hc a z
    obtain ⟨hj,he⟩ := s.unique_rep ((hb p).symm.trans hc)
    unfold L
    rw [hj, he]
  have hcont : Continuous L := by
    refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun z => ?_
    exact continuous_const.mul ((s.data size n).eval (i p) z.val).continuous
  let e : (s.data size n).Space ≃ₗ[ℂ] s.graph size n :=
    { toFun := fun F => ⟨(F, L F), hL F⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := fun _ => graph_ext rfl
      map_add' := fun _ _ => graph_ext rfl
      map_smul' := fun _ _ => graph_ext rfl }
  exact ⟨⟨e, (continuous_id.prodMk hcont).subtype_mk _, continuous_subtype_val.fst⟩,
    fun _ => rfl⟩

end EllipticSection

theorem ellipticCoordinates : EllipticCoordinatesStatement.{u,v,w,d,k} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B ω
  refine ⟨EllipticSection.exists_section P₀ B ω, ?_⟩
  intro I s size n H hh
  exact ⟨fun _ => EllipticSection.conditions_iff hh, s.hasCoordinates size n⟩

end Langlands.Endoscopy.Archimedean
