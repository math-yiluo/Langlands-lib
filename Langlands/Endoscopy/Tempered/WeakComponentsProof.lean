import Langlands.Endoscopy.Tempered.WeakComponents
import Langlands.Endoscopy.Tempered.WeakPacketProof

/-! # Levi coordinates on the component sums -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s t m n
namespace Signs
variable {I : Type i} [Fintype I] {D : Signs I}

omit [Fintype I] in
private theorem active_of_residual (i : I) (h : D.residual.Active i) : D.Active i := by
  change D.good i ∧ 0 < D.mult i % 2 at h
  exact ⟨h.1, by omega⟩

omit [Fintype I] in
private theorem sameScalar (D : Signs I) : D.residual.z = D.z := by
  funext i
  unfold z
  by_cases h : D.Active i
  · rw [ite_eq_left h]
    by_cases e : D.residual.Active i
    · rw [ite_eq_left e]
      exact ZMod.natCast_mod _ _
    · rw [ite_eq_right e]
      have hz : D.mult i % 2 = 0 := Nat.eq_zero_of_not_pos (fun h' => e ⟨h.1,h'⟩)
      rw [← ZMod.natCast_mod (D.mult i) 2, hz, Nat.cast_zero]
  · rw [ite_eq_right h, ite_eq_right (mt (active_of_residual i) h)]

private def inclusion (D : Signs I) : D.residual.raw →ₗ[Bit] D.raw :=
  Submodule.inclusion (by
    intro x hx
    exact ⟨fun i h => hx.1 i (mt (active_of_residual i) h), hx.2⟩)

variable (G : D.Presentation.{i,s}) (M : D.residual.Presentation.{i,m})

private theorem embedLevi : ∃ j, FromLevi G M j ∧ Function.Injective j := by
  let p := G.project.comp (inclusion D)
  have hker : LinearMap.ker M.project = LinearMap.ker p := by
    ext b
    rw [LinearMap.mem_ker, LinearMap.mem_ker, M.zero]
    change _ ↔ G.project (inclusion D b) = 0
    rw [G.zero, sameScalar]
    rfl
  let j := M.project.liftOfSurjective M.onto ⟨p,hker.le⟩
  have hj (b) : j (M.project b) = p b := LinearMap.equivOfSurjective_apply M.onto hker.le
  refine ⟨j, ?_, ?_⟩
  · intro b a e
    rw [hj]
    exact congrArg G.project (Subtype.ext e : inclusion D b = a)
  · intro u v e
    obtain ⟨b,rfl⟩ := M.onto u
    obtain ⟨d,rfl⟩ := M.onto v
    rw [hj, hj] at e
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, hker, LinearMap.mem_ker, map_sub, e, sub_self]

private def fixed (D : Signs I) (c : Regime) (i : I) : Prop :=
  c = .regular ∧ D.mult i = 2

private theorem inSum_iff (c : Regime) (x : G.S) : InSum G c x ↔
    ∃ a, G.project a = x ∧ ∀ i, fixed D c i → a.val i = 1 := by
  cases c with
  | regular => simp [InSum, fixed]
  | symplecticDouble | orthogonalTriple =>
    obtain ⟨a,ha⟩ := G.onto x
    exact ⟨fun _ => ⟨a,ha,fun _ h => by cases h.1⟩,fun _ => trivial⟩

omit [Fintype I] in
private theorem inactive_of_fixed {c : Regime} {i : I} (h : fixed D c i) :
    ¬ D.residual.Active i := by
  intro e
  have he : 0 < D.mult i % 2 := e.2
  rw [h.2] at he
  contradiction

omit [Fintype I] in
private theorem active_residual {c : Regime} (hc : D.Pattern c) (i : I)
    (ha : D.Active i) (h : ¬ fixed D c i) : D.residual.Active i := by
  refine ⟨ha.1, ?_⟩
  change 0 < D.mult i % 2
  cases c with
  | regular =>
    rcases (hc.2 i).2 with hi | hi
    · rw [hi]; decide
    · exact False.elim (h ⟨rfl,hi⟩)
  | symplecticDouble =>
    obtain ⟨j,hj,_,ho⟩ := hc
    have ne : i ≠ j := fun e => hj (e ▸ ha.1)
    rw [(ho i ne).2]; decide
  | orthogonalTriple =>
    obtain ⟨j,_,hj,ho⟩ := hc
    by_cases e : i = j
    · rw [e,hj]; decide
    · rw [(ho i e).2]; decide

private theorem coordinates {c : Regime} (hc : D.Pattern c)
    (j : M.S →ₗ[Bit] G.S) (hj : FromLevi G M j) (inj : Function.Injective j)
    (x₀ : X G c) : ∃ e : X G c ≃ M.S, e x₀ = 0 ∧ ∀ y, j (e y) = y.val - x₀.val := by
  obtain ⟨a,ha,fa⟩ := (inSum_iff G c x₀.val).mp x₀.property
  have hin (u : M.S) : InSum G c (j u + x₀.val) := by
    obtain ⟨b,rfl⟩ := M.onto u
    apply (inSum_iff G c _).mpr
    refine ⟨inclusion D b + a, ?_, ?_⟩
    · rw [map_add, ha, hj b (inclusion D b) rfl]
    · intro i hi
      change b.val i + a.val i = 1
      rw [b.property.1 i (inactive_of_fixed hi), zero_add, fa i hi]
  let r : M.S → X G c := fun u => ⟨j u + x₀.val, hin u⟩
  have bij : Function.Bijective r := by
    constructor
    · intro u v h
      apply inj
      exact add_right_cancel (congrArg Subtype.val h : j u + x₀.val = j v + x₀.val)
    · intro y
      obtain ⟨d,hd,fd⟩ := (inSum_iff G c y.val).mp y.property
      have hmem : (d - a : D.raw).val ∈ D.residual.raw := by
        refine ⟨?_, (d - a : D.raw).property.2⟩
        intro i hi
        change d.val i - a.val i = 0
        by_cases h : fixed D c i
        · rw [fd i h, fa i h, sub_self]
        · have h' : ¬ D.Active i := fun ha => hi (active_residual hc i ha h)
          rw [d.property.1 i h', a.property.1 i h', sub_self]
      let b : D.residual.raw := ⟨_,hmem⟩
      refine ⟨M.project b, Subtype.ext ?_⟩
      change j (M.project b) + x₀.val = y.val
      rw [hj b (d - a) rfl, map_sub, hd, ha, sub_add_cancel]
  let e := Equiv.ofBijective r bij
  have eqn (y : X G c) : j (e.symm y) = y.val - x₀.val := by
    apply eq_sub_iff_add_eq.mpr
    exact congrArg Subtype.val (e.apply_symm_apply y)
  refine ⟨e.symm, inj ?_, eqn⟩
  rw [eqn, sub_self, map_zero]

private theorem compare (U : D.Presentation.{i,t}) (L : D.residual.Presentation.{i,n})
    (c : Regime) (hc : D.Pattern c) : Comparison G M U L c := by
  obtain ⟨f,hf,_⟩ := identifies G U
  obtain ⟨g,hg,_⟩ := identifies M L
  obtain ⟨j,hj,ij⟩ := embedLevi G M
  obtain ⟨k,hk,ik⟩ := embedLevi U L
  have square (u : M.S) : f (j u) = k (g u) := by
    obtain ⟨b,rfl⟩ := M.onto u
    rw [hj b (inclusion D b) rfl, hg, hf, hk b (inclusion D b) rfl]
  have sums (x : G.S) : InSum G c x ↔ InSum U c (f x) := by
    rw [inSum_iff, inSum_iff]
    simp only [← hf, f.injective.eq_iff]
  let loc : X G c ≃ X U c := Equiv.subtypeEquiv f.toEquiv sums
  refine ⟨f,g,j,k,loc,hf,hg,hj,ij,hk,ik,square,fun _ => rfl,?_⟩
  intro x
  obtain ⟨x₀,rfl⟩ := loc.surjective x
  obtain ⟨e,h₀,he⟩ := coordinates G M hc j hj ij x₀
  refine ⟨x₀,rfl,e,h₀,fun y => ⟨he y,?_⟩⟩
  rw [← square, he, map_sub]
  rfl

end Signs

theorem weakComponents : WeakComponentsStatement.{i,s,t,m,n} := by
  intro I _ D G M U L c hc
  exact Signs.compare G M U L c hc

end Langlands.Endoscopy.Tempered.WeakGlobalization
