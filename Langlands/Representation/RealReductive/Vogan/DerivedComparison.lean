import Langlands.Representation.RealReductive.Vogan.CochainComparison

/-! # Comparison on derived right adjoint values of pair modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open ModuleCochainComplex

universe u v u' v' w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

/-- The choices witnessing a derived value, retaining the augmentation,
counits and projection on cycles. -/
structure DerivedPresentation (i : P.RelativePairHom Q) (n : ℕ)
    (X : ModuleRep.{u, v, w} P) (H : ModuleRep.{u', v', w'} Q) where
  I : ModuleCochainComplex.{u, v, w} P
  J : ModuleCochainComplex.{u', v', w} Q
  a : X.Space →ₗ[ℂ] (I.term 0).Space
  ha : X.Intertwines (I.term 0) a
  inj : Function.Injective a
  range : LinearMap.range a = LinearMap.ker (I.d 0)
  exactness : ∀ k, LinearMap.range (I.d k) = LinearMap.ker (I.d (k + 1))
  injectives : ∀ k, (I.term k).IsInjective
  c : ∀ k, (J.term k).Space →ₗ[ℂ] (I.term k).Space
  hc : ∀ k, ModuleRep.IsRightAdjointValue i (I.term k) (J.term k) (c k)
  hd : ∀ k, (c (k + 1)).comp (J.d k) = (I.d k).comp (c k)
  p : LinearMap.ker (J.d n) →ₗ[ℂ] H.Space
  surj : Function.Surjective p
  ker : LinearMap.ker p = (J.boundaries n).comap (LinearMap.ker (J.d n)).subtype
  hp : (ModuleRep.kerModule (J.d_intertwines n)).Intertwines H p

namespace DerivedPresentation

variable {i : P.RelativePairHom Q} {n : ℕ} {X Y Z : ModuleRep.{u, v, w} P}
  {H M N : ModuleRep.{u', v', w'} Q}

theorem nonempty (h : IsDerivedRightAdjointValue i n X H) : Nonempty (DerivedPresentation i n X H) := by
  obtain ⟨I, J, ⟨hi, a, ha, hinj, hr, he⟩, ⟨c, hc, hd⟩, p, hs, hk, hg, hl⟩ := h
  refine ⟨⟨I, J, a, ha, hinj, hr, he, hi, c, hc, hd, p, hs, hk, ?_, ?_⟩⟩
  · intro k x
    obtain ⟨_, hx⟩ := hg k x
    exact hx
  · intro A x
    obtain ⟨_, hx⟩ := hl A x
    exact hx

/-- Compatibility of a map on cohomology with a map on the input via
comparisons of the two complexes in the presentations. -/
def Lifts (D : DerivedPresentation i n X H) (E : DerivedPresentation i n Y M)
    (r : X.Space →ₗ[ℂ] Y.Space) (s : H.Space →ₗ[ℂ] M.Space) : Prop :=
  ∃ (f : Comparison D.I E.I) (g : Comparison D.J E.J),
    (f.app 0).comp D.a = E.a.comp r ∧
    (∀ k, (E.c k).comp (g.app k) = (f.app k).comp (D.c k)) ∧
    ∀ x : LinearMap.ker (D.J.d n), s (D.p x) = E.p ⟨g.app n x, g.maps_cycles n x.property⟩

theorem lifts (D : DerivedPresentation i n X H) (E : DerivedPresentation i n Y M)
    {r : X.Space →ₗ[ℂ] Y.Space} (hr : X.Intertwines Y r) :
    ∃ s : H.Space →ₗ[ℂ] M.Space, H.Intertwines M s ∧ D.Lifts E r s := by
  obtain ⟨f, hf⟩ := Comparison.extend D.ha D.inj D.range D.exactness E.ha E.range.le E.injectives hr
  obtain ⟨g, hg⟩ := f.rightAdjoint D.hc D.hd E.hc E.hd
  let A := ModuleRep.kerModule (D.J.d_intertwines n)
  let B := ModuleRep.kerModule (E.J.d_intertwines n)
  let t : A.Space →ₗ[ℂ] B.Space := ((g.app n).comp (LinearMap.ker (D.J.d n)).subtype).codRestrict
    (LinearMap.ker (E.J.d n)) (fun x => g.maps_cycles n x.property)
  have ht : A.Intertwines B t := ⟨fun k x => Subtype.ext ((g.int n).1 k x),
    fun a x => Subtype.ext ((g.int n).2 a x)⟩
  have hk : LinearMap.ker D.p ≤ LinearMap.ker (E.p.comp t) := by
    rw [D.ker]
    intro x hx
    change t x ∈ LinearMap.ker E.p
    rw [E.ker]
    exact g.maps_boundaries n (x := x.val) hx
  let s := D.p.liftOfSurjective D.surj ⟨E.p.comp t, hk⟩
  have hs : s.comp D.p = E.p.comp t := LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply D.surj hk
  have h (x : A.Space) : s (D.p x) = E.p (t x) := LinearMap.congr_fun hs x
  refine ⟨s, ⟨?_, ?_⟩, f, g, hf, hg, h⟩
  · intro k y
    obtain ⟨x, rfl⟩ := D.surj y
    change s (H.groupAction k (D.p x)) = M.groupAction k (s (D.p x))
    rw [← show D.p (A.groupAction k x) = H.groupAction k (D.p x) from D.hp.1 k x,
      h, h, ht.1 k x]
    exact E.hp.1 k (t x)
  · intro a y
    obtain ⟨x, rfl⟩ := D.surj y
    change s (H.lieAction a (D.p x)) = M.lieAction a (s (D.p x))
    rw [← show D.p (A.lieAction a x) = H.lieAction a (D.p x) from D.hp.2 a x,
      h, h, ht.2 a x]
    exact E.hp.2 a (t x)

variable {D : DerivedPresentation i n X H} {E : DerivedPresentation i n Y M}
  {F : DerivedPresentation i n Z N}

theorem Lifts.comp {r : X.Space →ₗ[ℂ] Y.Space} {s : H.Space →ₗ[ℂ] M.Space}
    {r' : Y.Space →ₗ[ℂ] Z.Space} {s' : M.Space →ₗ[ℂ] N.Space}
    (h' : E.Lifts F r' s') (h : D.Lifts E r s) : D.Lifts F (r'.comp r) (s'.comp s) := by
  obtain ⟨f, g, hf, hg, hs⟩ := h
  obtain ⟨f', g', hf', hg', hs'⟩ := h'
  refine ⟨f'.comp f, g'.comp g, ?_, fun k => ?_, fun x => ?_⟩
  · simp only [Comparison.comp, LinearMap.comp_assoc, hf]
    rw [← LinearMap.comp_assoc, hf', LinearMap.comp_assoc]
  · simp only [Comparison.comp]
    rw [← LinearMap.comp_assoc, hg', LinearMap.comp_assoc, hg, LinearMap.comp_assoc]
  · rw [LinearMap.comp_apply, hs, hs']
    rfl

theorem lifts_id (D : DerivedPresentation i n X H) : D.Lifts D LinearMap.id LinearMap.id :=
  ⟨Comparison.identity _, Comparison.identity _, rfl, fun _ => rfl, fun _ => rfl⟩

theorem Lifts.unique {r : X.Space →ₗ[ℂ] X.Space} {s t : H.Space →ₗ[ℂ] H.Space}
    (h : D.Lifts D r s) (h' : D.Lifts D r t) : s = t := by
  obtain ⟨f, g, hf, hg, hs⟩ := h
  obtain ⟨f', g', hf', hg', ht⟩ := h'
  have hi : D.I.IsInjectiveResolution X :=
    ⟨D.injectives, D.a, D.ha, D.inj, D.range, D.exactness⟩
  have hz : LinearMap.ker (D.I.d 0) ≤ LinearMap.ker (f.app 0 - f'.app 0) := by
    rw [← D.range, LinearMap.range_le_ker_iff, LinearMap.sub_comp, hf, hf', sub_self]
  have hNull := cochainNullHomotopy _ _ P D.I X (fun k => f.app k - f'.app k) hi
    (fun k => (f.int k).sub (f'.int k)) (fun k => by
      rw [LinearMap.sub_comp, f.comm, f'.comm, LinearMap.comp_sub]) hz n
  have hJ := hNull.of_termwise_rightAdjoint D.c D.hc D.hd (g := fun k => g.app k - g'.app k)
    (fun k => (g.int k).sub (g'.int k)) (fun k => by
      rw [LinearMap.comp_sub, hg, hg', LinearMap.sub_comp])
  ext y
  obtain ⟨x, rfl⟩ := D.surj y
  rw [hs, ht, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, D.ker]
  exact hJ.maps_cycles_to_boundaries x

/-- Existence of lifts on any two fixed presentations. -/
def DerivedComparisonStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    (K' : Type u') [Group K'] [TopologicalSpace K']
    (L' : Type v') [LieRing L'] [LieAlgebra ℂ L'] (Q : HarishChandraPair K' L')
    (i : P.RelativePairHom Q) (n : ℕ) (X Y : ModuleRep.{u, v, w} P)
    (H M : ModuleRep.{u', v', w'} Q) (D : DerivedPresentation i n X H)
    (E : DerivedPresentation i n Y M) (r : X.Space →ₗ[ℂ] Y.Space), X.Intertwines Y r →
    ∃ s : H.Space →ₗ[ℂ] M.Space, H.Intertwines M s ∧ D.Lifts E r s

theorem derivedComparison : DerivedComparisonStatement.{u, v, u', v', w, w'} := by
  intro K _ _ L _ _ P K' _ _ L' _ _ Q i n X Y H M D E r hr
  exact D.lifts E hr

#check DerivedComparisonStatement

end DerivedPresentation
end Langlands.Archimedean.HarishChandraPair
