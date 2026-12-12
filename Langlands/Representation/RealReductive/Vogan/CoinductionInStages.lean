import Langlands.Representation.RealReductive.Vogan.CohomologicalInduction

/-! # Restriction and coinduction in stages -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' u'' v'' w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {S : HarishChandraPair K'' L''}

/-- Compose the group and Lie algebra maps of two relative pairs. -/
def RelativePairHom.comp (j : Q.RelativePairHom S) (i : P.RelativePairHom Q) :
    P.RelativePairHom S where
  groupHom := j.groupHom.comp i.groupHom
  lieHom := j.lieHom.comp i.lieHom
  map_kAlgebra X hX := j.map_kAlgebra _ (i.map_kAlgebra X hX)
  map_ad k X := by
    change j.lieHom (i.lieHom (P.ad k X)) =
      S.ad (j.groupHom (i.groupHom k)) (j.lieHom (i.lieHom X))
    rw [i.map_ad, j.map_ad]

theorem RelativePairHom.IsGeometric.comp {i : P.RelativePairHom Q} {j : Q.RelativePairHom S}
    (hj : j.IsGeometric) (hi : i.IsGeometric) : (j.comp i).IsGeometric :=
  ⟨hj.1.comp hi.1, fun γ X h => hj.2 _ _ (hi.2 γ X h)⟩

namespace ModuleRep

/-- Restriction of a module along a geometric pair map preserves the carrier. -/
abbrev restrictAlong (Y : ModuleRep.{u', v', w} Q) (i : P.RelativePairHom Q) (hi : i.IsGeometric) :
    ModuleRep.{u, v, w} P where
  Space := Y.Space
  groupAction := Y.groupAction.comp i.groupHom
  lieAction := Y.lieAction.comp i.lieHom
  isGKModule := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have : Module.Finite ℂ (orbitSpan Y.groupAction x) := Y.isGKModule.1 x
      apply Submodule.finiteDimensional_of_le
        (S₁ := orbitSpan (Y.groupAction.comp i.groupHom) x) (S₂ := orbitSpan Y.groupAction x)
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨i.groupHom k, rfl⟩
    · intro x ℓ
      exact (Y.isGKModule.2.1 x ℓ).comp hi.1
    · intro γ X h x ℓ
      exact Y.isGKModule.2.2.1 _ _ (hi.2 γ X h) x ℓ
    · intro k X x
      change Y.groupAction (i.groupHom k) (Y.lieAction (i.lieHom X) x) =
        Y.lieAction (i.lieHom (P.ad k X)) (Y.groupAction (i.groupHom k) x)
      rw [i.map_ad]
      exact Y.isGKModule.2.2.2 _ _ _

private theorem restrict_intertwines {i : P.RelativePairHom Q} (hi : i.IsGeometric)
    {X Y : ModuleRep.{u', v', w} Q} {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.Intertwines Y f) :
    (X.restrictAlong i hi).Intertwines (Y.restrictAlong i hi) f :=
  ⟨fun k x => hf.1 (i.groupHom k) x, fun a x => hf.2 (i.lieHom a) x⟩

private theorem counit_comp_intertwines {i : P.RelativePairHom Q}
    {W : ModuleRep.{u, v, w} P} {V : ModuleRep.{u', v', w} Q}
    {ε : V.Space →ₗ[ℂ] W.Space} (h : IsRightAdjointValue i W V ε)
    {T : ModuleRep.{u', v', w} Q} {f : T.Space →ₗ[ℂ] V.Space} (hf : T.Intertwines V f) :
    (T.restrictAlong i h.1).Intertwines W (ε.comp f) := by
  refine ⟨fun k x => ?_, fun a x => ?_⟩
  · change ε (f (T.groupAction (i.groupHom k) x)) = W.groupAction k (ε (f x))
    exact (congrArg ε (hf.1 (i.groupHom k) x)).trans (h.2.1 k (f x))
  · change ε (f (T.lieAction (i.lieHom a) x)) = W.lieAction a (ε (f x))
    exact (congrArg ε (hf.2 (i.lieHom a) x)).trans (h.2.2.1 a (f x))

/-- Coinduction sends an injective module to an injective module because restriction
preserves injections and the counit represents the factorization through the coinduced module. -/
theorem IsRightAdjointValue.injective {i : P.RelativePairHom Q}
    {W : ModuleRep.{u, v, w} P} {V : ModuleRep.{u', v', w} Q}
    {ε : V.Space →ₗ[ℂ] W.Space} (h : IsRightAdjointValue i W V ε) (hW : W.IsInjective) :
    V.IsInjective := by
  intro X Y a f ha hin hf
  obtain ⟨d, hd, hdComp⟩ := hW (X.restrictAlong i h.1) (Y.restrictAlong i h.1) a (ε.comp f)
    (restrict_intertwines h.1 ha) hin (counit_comp_intertwines h hf)
  obtain ⟨g, ⟨hg, hgComp⟩, _⟩ := h.2.2.2 Y d hd.1 hd.2
  have hX := counit_comp_intertwines h hf
  obtain ⟨l, ⟨hl, hlComp⟩, hUniq⟩ := h.2.2.2 X (ε.comp f) hX.1 hX.2
  refine ⟨g, hg, ?_⟩
  have hga : X.Intertwines V (g.comp a) := by
    refine ⟨fun k x => ?_, fun b x => ?_⟩
    · exact (congrArg g (ha.1 k x)).trans (hg.1 k (a x))
    · exact (congrArg g (ha.2 b x)).trans (hg.2 b (a x))
  have hComp : ε.comp (g.comp a) = ε.comp f := by
    exact (LinearMap.comp_assoc a g ε).symm.trans ((congrArg (fun e => e.comp a) hgComp).trans hdComp)
  exact (hUniq _ ⟨hga, hComp⟩).trans (hUniq _ ⟨hf, rfl⟩).symm

end ModuleRep

/-- The counit for the composite right adjoint is the composite of the two counits. -/
def CoinductionInStagesStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (K' : Type u') [Group K'] [TopologicalSpace K'] (L' : Type v') [LieRing L'] [LieAlgebra ℂ L']
    (K'' : Type u'') [Group K''] [TopologicalSpace K''] (L'' : Type v'') [LieRing L''] [LieAlgebra ℂ L'']
    (P : HarishChandraPair K L) (Q : HarishChandraPair K' L') (S : HarishChandraPair K'' L'')
    (i : P.RelativePairHom Q) (j : Q.RelativePairHom S)
    (W : ModuleRep.{u, v, w} P) (V : ModuleRep.{u', v', w} Q) (U : ModuleRep.{u'', v'', w} S)
    (ε : V.Space →ₗ[ℂ] W.Space) (η : U.Space →ₗ[ℂ] V.Space),
    ModuleRep.IsRightAdjointValue i W V ε → ModuleRep.IsRightAdjointValue j V U η →
      ModuleRep.IsRightAdjointValue (j.comp i) W U (ε.comp η)

theorem coinductionInStages : CoinductionInStagesStatement.{u, v, u', v', u'', v'', w} := by
  intro K _ _ L _ _ K' _ _ L' _ _ K'' _ _ L'' _ _ P Q S i j W V U ε η hi hj
  refine ⟨hj.1.comp hi.1, ?_, ?_, ?_⟩
  · intro k x
    change ε (η (U.groupAction (j.groupHom (i.groupHom k)) x)) = W.groupAction k (ε (η x))
    rw [hj.2.1, hi.2.1]
  · intro a x
    change ε (η (U.lieAction (j.lieHom (i.lieHom a)) x)) = W.lieAction a (ε (η x))
    rw [hj.2.2.1, hi.2.2.1]
  · intro T f hfK hfL
    let Tq := T.restrictAlong j hj.1
    obtain ⟨g, ⟨hg, hgEq⟩, hgUnique⟩ := hi.2.2.2 Tq f hfK hfL
    obtain ⟨h, ⟨hh, hhEq⟩, hhUnique⟩ := hj.2.2.2 T g hg.1 hg.2
    refine ⟨h, ⟨hh, (LinearMap.comp_assoc h η ε).trans ((congrArg ε.comp hhEq).trans hgEq)⟩, ?_⟩
    intro h' hh'
    have hη := ModuleRep.counit_comp_intertwines hj hh'.1
    have hηEq : η.comp h' = g :=
      hgUnique (η.comp h') ⟨hη, (LinearMap.comp_assoc h' η ε).symm.trans hh'.2⟩
    exact hhUnique h' ⟨hh'.1, hηEq⟩

theorem ModuleCochainComplex.IsRightAdjointComplex.comp
    {i : P.RelativePairHom Q} {j : Q.RelativePairHom S}
    {I : ModuleCochainComplex.{u, v, w} P} {J : ModuleCochainComplex.{u', v', w} Q}
    {A : ModuleCochainComplex.{u'', v'', w} S}
    (hi : I.IsRightAdjointComplex i J) (hj : J.IsRightAdjointComplex j A) :
    I.IsRightAdjointComplex (j.comp i) A := by
  obtain ⟨ε, hε, hεd⟩ := hi
  obtain ⟨η, hη, hηd⟩ := hj
  refine ⟨fun k => (ε k).comp (η k), fun k => coinductionInStages
    K L K' L' K'' L'' P Q S i j (I.term k) (J.term k) (A.term k) (ε k) (η k) (hε k) (hη k), ?_⟩
  intro k
  rw [LinearMap.comp_assoc, hηd, ← LinearMap.comp_assoc, hεd, LinearMap.comp_assoc]

#check CoinductionInStagesStatement

end Langlands.Archimedean.HarishChandraPair
