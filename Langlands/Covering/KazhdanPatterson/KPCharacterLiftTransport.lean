import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Transport of the lifting relation along equivalences -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {hn : (n : F) ≠ 0}
  {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The lifting relation only depends on the representation of `GL_r(F)` up to equivalence. -/
theorem IsKPCharacterLift.of_equiv_right
    {V W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W} {π' : Representation ℂ (GeneralLinear r F) W'}
    (h : IsKPCharacterLift hn K H c D ε πt π) (e : π.Equiv π') :
    IsKPCharacterLift hn K H c D ε πt π' := by
  let _ := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  obtain ⟨hirr, hgen, hπirr, hπt, hπ, hchar⟩ := h
  refine ⟨hirr, hgen, (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hπirr, hπt,
    isAdmissible_of_equiv e hπ, fun x hx => ?_⟩
  obtain ⟨a, b, ha, hb, heq⟩ := hchar x hx
  refine ⟨a, b, ha, fun t ht => ?_, heq⟩
  exact (JacquetLanglands.hasCharacterValue_iff_of_equivariant π hπ π' _ e.toLinearEquiv
    (fun g v => Representation.IntertwiningMap.isIntertwining π π' e.toIntertwiningMap g v)
    t (b t)).mp (hb t ht)

/-- The lifting relation only depends on the representation of the cover up to equivalence. -/
theorem IsKPCharacterLift.of_equiv_left
    {V V' W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {πt' : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V'}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε πt π) (e : πt.Equiv πt') :
    IsKPCharacterLift hn K H c D ε πt' π := by
  let _ := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨hirr, hgen, hπirr, hπt, hπ, hchar⟩ := h
  have hint : ∀ g v, e (πt g v) = πt' g (e v) := fun g v =>
    Representation.IntertwiningMap.isIntertwining πt πt' e.toIntertwiningMap g v
  refine ⟨(CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp hirr, fun a v => ?_,
    hπirr, isAdmissible_of_equiv e hπt, hπ, fun x hx => ?_⟩
  · obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
    change πt' _ (e w) = _ • e w
    rw [← hint, hgen, map_smul]
  · obtain ⟨a, b, ha, hb, heq⟩ := hchar x hx
    exact ⟨a, b, (JacquetLanglands.hasCharacterValue_iff_of_equivariant πt hπt πt' _
      e.toLinearEquiv hint _ a).mp ha, hb, heq⟩

end Langlands.KazhdanPatterson
