import Langlands.Representation.RealReductive.VoganScalarDirections
import Langlands.Representation.RealReductive.VoganSplitDerived

/-! # Derived induction through a split extension at fixed kernel character -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.SplitPairInduction
universe u v w z
variable {K K' : Type u} [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K']
  {L M N B : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [LieRing B] [LieAlgebra ℂ B]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M} {A : HarishChandraPair K' B}
  (D : SplitPairInduction P Q N) (i : A.RelativePairHom P) (hi : i.IsGeometric)
  (h₁ : ∀ γ x, A.IsTangent γ x → γ 0 = 1)
  {F : ModuleRep.{u,v,v} Q} (S : ScalarDirections F) (e : F.Space ≃ₗ[ℂ] N)
  (he : ∀ x, S.dir x = D.incl (e x))

/-- Kernel directions in the pullback have zero component in the section coordinate. -/
def pullDirections (he : ∀ x, S.dir x = D.incl (e x)) :
    ScalarDirections (F.restrictAlong (D.pullMap i) (D.pullMap_isGeometric i hi)) where
  dir := (D.pullIncl i).toLinearMap.comp e.toLinearMap
  weight := S.weight
  group k x := by
    refine Subtype.ext (Prod.ext (map_zero (A.ad k)).symm ?_)
    change D.incl (e (F.groupAction (i.groupHom k) x)) = Q.ad (i.groupHom k) (D.incl (e x))
    rw [← he,← he,S.group]
  bracket y x := by
    refine Subtype.ext (Prod.ext (lie_zero y.val.1).symm ?_)
    change D.incl (e (F.lieAction y.val.2 x)) = ⁅y.val.2,D.incl (e x)⁆
    rw [← he,← he,S.bracket]
  fixed k := S.fixed (i.groupHom k)
  killed y := S.killed y.val.2

variable {χ : Module.Dual ℂ N} (hw : ∀ x, S.weight x = χ (e x))

include he hw in
theorem derived_kernelCharacter {X : ModuleRep.{u,v,max v w} (D.pullPair i)} {n : ℕ}
    {H : ModuleRep.{u,v,z} Q} (hx : (D.pull i hi h₁).HasKernelCharacter χ X)
    (h : IsDerivedRightAdjointValue (D.pullMap i) n X H) : D.HasKernelCharacter χ H := by
  let U := D.pullDirections i hi S e he
  have ha : U.Acts X := by
    intro y x
    change X.lieAction ((D.pull i hi h₁).incl (e y)) x = S.weight y • x
    rw [hx,hw]
  have hb : S.Acts H := ScalarDirections.derived (D.pull i hi h₁).one D.one U S
    (fun y => (he y).symm) (fun _ => rfl) ha h
  intro y x
  obtain ⟨t,rfl⟩ := e.surjective y
  rw [← he,← hw,hb]

include he hw in
/-- Derived coinduction between modules with a common invariant kernel character
can be checked on the sections. -/
theorem derived_pull_iff {X : ModuleRep.{u,v,max u v w} (D.pullPair i)} {n : ℕ}
    {H : ModuleRep.{u,v,z} Q} (hx : (D.pull i hi h₁).HasKernelCharacter χ X)
    (hh : D.HasKernelCharacter χ H) :
    IsDerivedRightAdjointValue (D.pullMap i) n X H ↔
    IsDerivedRightAdjointValue i n ((D.pull i hi h₁).onSection X) (D.onSection H) := by
  refine ⟨onSection_derived.{u,v,max u w,z} D i hi h₁,
    fun h => D.derived_of_section i hi h₁ h hh (fun V hv => ?_)⟩
  exact derived_kernelCharacter.{u,v,max u w,max u v w} D i hi h₁ S e he hw hx hv

end Langlands.Archimedean.HarishChandraPair.SplitPairInduction
