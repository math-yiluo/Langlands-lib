import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-!
# Degree zero of a right adjoint complex

For an injective resolution and its witnessed termwise right adjoint,
the ordinary right adjoint value identifies the cohomology in degree zero.
-/

namespace Langlands.Archimedean.HarishChandraPair

noncomputable section

universe u v u' v' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

namespace ModuleRep

variable {i : P.RelativePairHom Q} {W W' : ModuleRep.{u, v, w} P}
  {V V' T : ModuleRep.{u', v', w} Q} {c : V.Space →ₗ[ℂ] W.Space}

private theorem rightAdjointValue_postcompose
    (hc : IsRightAdjointValue i W V c) (e : W.Space ≃ₗ[ℂ] W'.Space)
    (he : W.Intertwines W' e.toLinearMap) :
    IsRightAdjointValue i W' V (e.toLinearMap.comp c) := by
  have hK (k : K) (x : W.Space) : e (W.groupAction k x) = W'.groupAction k (e x) := he.1 k x
  have hL (a : L) (x : W.Space) : e (W.lieAction a x) = W'.lieAction a (e x) := he.2 a x
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · intro k x
    exact (congrArg e (hc.2.1 k x)).trans (hK k (c x))
  · intro a x
    exact (congrArg e (hc.2.2.1 a x)).trans (hL a (c x))
  · intro Y f hfK hfL
    let f₀ := e.symm.toLinearMap.comp f
    have hf₀K (k : K) (x : Y.Space) :
        f₀ (Y.groupAction (i.groupHom k) x) = W.groupAction k (f₀ x) := by
      apply e.injective
      rw [hK]
      simpa only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using hfK k x
    have hf₀L (a : L) (x : Y.Space) :
        f₀ (Y.lieAction (i.lieHom a) x) = W.lieAction a (f₀ x) := by
      apply e.injective
      rw [hL]
      simpa only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] using hfL a x
    obtain ⟨g, hg, hUnique⟩ := hc.2.2.2 Y f₀ hf₀K hf₀L
    refine ⟨g, ⟨hg.1, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro x
      change e (c (g x)) = f x
      have h := LinearMap.congr_fun hg.2 x
      change c (g x) = e.symm (f x) at h
      rw [h, e.apply_symm_apply]
    · rintro g' ⟨hg', hcg'⟩
      apply hUnique g'
      refine ⟨hg', LinearMap.ext fun x => e.injective ?_⟩
      change e (c (g' x)) = e (e.symm (f x))
      rw [e.apply_symm_apply]
      exact LinearMap.congr_fun hcg' x

private theorem eq_of_same_counit (hc : IsRightAdjointValue i W V c)
    {f g : T.Space →ₗ[ℂ] V.Space} (hf : T.Intertwines V f) (hg : T.Intertwines V g)
    (h : c.comp f = c.comp g) : f = g := by
  have hK (k : K) (x : T.Space) :
      (c.comp f) (T.groupAction (i.groupHom k) x) = W.groupAction k ((c.comp f) x) :=
    (congrArg c (hf.1 (i.groupHom k) x)).trans (hc.2.1 k (f x))
  have hL (a : L) (x : T.Space) :
      (c.comp f) (T.lieAction (i.lieHom a) x) = W.lieAction a ((c.comp f) x) :=
    (congrArg c (hf.2 (i.lieHom a) x)).trans (hc.2.2.1 a (f x))
  obtain ⟨r, _, hUnique⟩ := hc.2.2.2 T (c.comp f) hK hL
  exact (hUnique f ⟨hf, rfl⟩).trans (hUnique g ⟨hg, h.symm⟩).symm

private theorem equivalent_of_rightAdjointValue (hc : IsRightAdjointValue i W V c)
    {c' : V'.Space →ₗ[ℂ] W.Space} (hc' : IsRightAdjointValue i W V' c') :
    V.IsEquivalent V' := by
  obtain ⟨f, hf, _⟩ := hc'.2.2.2 V c hc.2.1 hc.2.2.1
  obtain ⟨g, hg, _⟩ := hc.2.2.2 V' c' hc'.2.1 hc'.2.2.1
  have hgf : g.comp f = LinearMap.id := by
    refine eq_of_same_counit hc (hg.1.comp hf.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ?_
    rw [← LinearMap.comp_assoc, hg.2, hf.2, LinearMap.comp_id]
  have hfg : f.comp g = LinearMap.id := by
    refine eq_of_same_counit hc' (hf.1.comp hg.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ?_
    rw [← LinearMap.comp_assoc, hf.2, hg.2, LinearMap.comp_id]
  have hl : Function.LeftInverse g f := fun x => LinearMap.congr_fun hgf x
  have hr : Function.RightInverse g f := fun x => LinearMap.congr_fun hfg x
  exact ⟨LinearEquiv.ofBijective f ⟨hl.injective, hr.surjective⟩, hf.1⟩

end ModuleRep

/-- On any witnessed termwise right adjoint complex of an injective
resolution, degree zero is the ordinary right adjoint value. -/
def CoinductionZeroCohomologyStatement
    (i : P.RelativePairHom Q) (W : ModuleRep.{u, v, w} P) (V : ModuleRep.{u', v', w} Q)
    (c : V.Space →ₗ[ℂ] W.Space) (I : ModuleCochainComplex.{u, v, w} P)
    (J : ModuleCochainComplex.{u', v', w} Q) : Prop :=
  ModuleRep.IsRightAdjointValue i W V c →
    I.IsInjectiveResolution W → I.IsRightAdjointComplex i J → J.IsCohomology 0 V

theorem coinductionZeroCohomology
    (i : P.RelativePairHom Q) (W : ModuleRep.{u, v, w} P) (V : ModuleRep.{u', v', w} Q)
    (c : V.Space →ₗ[ℂ] W.Space) (I : ModuleCochainComplex.{u, v, w} P)
    (J : ModuleCochainComplex.{u', v', w} Q) : CoinductionZeroCohomologyStatement i W V c I J := by
  rintro hc ⟨_, a, ha, haInj, haRange, _⟩ ⟨ε, hε, hεd⟩
  let D := ModuleRep.kerModule (I.d_intertwines 0)
  let C := ModuleRep.kerModule (J.d_intertwines 0)
  let a₀ : W.Space →ₗ[ℂ] D.Space := a.codRestrict _ fun x => haRange ▸ LinearMap.mem_range_self a x
  have hA : W.Intertwines D a₀ :=
    ⟨fun k x => Subtype.ext (ha.1 k x), fun X x => Subtype.ext (ha.2 X x)⟩
  have hSurj : Function.Surjective a₀ := by
    intro x
    have hx : x.val ∈ LinearMap.range a := haRange.symm ▸ x.prop
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  let b := LinearEquiv.ofBijective a₀ ⟨fun _ _ h => haInj (congrArg Subtype.val h), hSurj⟩
  have hV := ModuleRep.rightAdjointValue_postcompose hc b hA
  have hC := coinductionKernels K L K' L' P Q i (I.term 0) (I.term 1) (J.term 0) (J.term 1)
    (I.d 0) (J.d 0) (ε 0) (ε 1) (I.d_intertwines 0) (J.d_intertwines 0)
    (hεd 0) (hε 0) (hε 1)
  obtain ⟨e, he⟩ := ModuleRep.equivalent_of_rightAdjointValue hC hV
  refine ⟨e.toLinearMap, e.surjective, ?_, ?_, ?_⟩
  · rw [LinearMap.ker_eq_bot.mpr e.injective]
    ext x
    change x = 0 ↔ x.val = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · intro k x
    exact ⟨(C.groupAction k x).prop, he.1 k x⟩
  · intro X x
    exact ⟨(C.lieAction X x).prop, he.2 X x⟩

#check CoinductionZeroCohomologyStatement

end

end Langlands.Archimedean.HarishChandraPair
