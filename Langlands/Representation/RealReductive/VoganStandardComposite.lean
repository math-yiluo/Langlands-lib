import Langlands.Representation.RealReductive.VoganCoinductionExact
import Langlands.Representation.RealReductive.VoganStandardComparison
import Langlands.Representation.RealReductive.Vogan.CoinductionDegreeZero
import Langlands.Representation.RealReductive.Vogan.CoinductionZeroCohomology

/-! # Standard induction as one derived right adjoint -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair

universe u v u' v' w z z'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {i : P.RelativePairHom Q} {n : ℕ} {X Y : ModuleRep.{u,v,w} P}
  {H : ModuleRep.{u',v',z} Q} {M : ModuleRep.{u',v',z'} Q}

namespace IsDerivedRightAdjointValue

theorem of_equivalent (h : IsDerivedRightAdjointValue i n X H) (he : H.IsEquivalent M) :
    IsDerivedRightAdjointValue i n X M := by
  obtain ⟨I,J,hi,hj,hc⟩ := h
  exact ⟨I,J,hi,hj,hc.of_equivalent he⟩

private theorem equivalent_same {N : ModuleRep.{u',v',z} Q}
    (h : IsDerivedRightAdjointValue i n X H) (h' : IsDerivedRightAdjointValue i n X N) :
    H.IsEquivalent N := by
  obtain ⟨D⟩ := DerivedPresentation.nonempty h
  obtain ⟨E⟩ := DerivedPresentation.nonempty h'
  have hid : X.Intertwines X LinearMap.id := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s, hs, es⟩ := D.lifts E hid
  obtain ⟨t, _, et⟩ := E.lifts D hid
  have hts : t.comp s = LinearMap.id := (et.comp es).unique D.lifts_id
  have hst : s.comp t = LinearMap.id := (es.comp et).unique E.lifts_id
  have hb : Function.Bijective s := ⟨Function.LeftInverse.injective (g := t)
    (fun x => LinearMap.congr_fun hts x), fun y => ⟨t y, LinearMap.congr_fun hst y⟩⟩
  exact ⟨LinearEquiv.ofBijective s hb, hs⟩

/-- The output is independent of the chosen presentation and output universe. -/
theorem equivalent (h : IsDerivedRightAdjointValue i n X H)
    (h' : IsDerivedRightAdjointValue i n X M) : H.IsEquivalent M := by
  obtain ⟨I,J,hi,hj,hc⟩ := h
  obtain ⟨I',J',hi',hj',hc'⟩ := h'
  have h₁ : IsDerivedRightAdjointValue i n X (J.cohomologyModule n) :=
    ⟨I, J, hi, hj, J.isCohomology n⟩
  have h₂ : IsDerivedRightAdjointValue i n X (J'.cohomologyModule n) :=
    ⟨I', J', hi', hj', J'.isCohomology n⟩
  exact hc.equivalent.symm.trans ((h₁.equivalent_same h₂).trans hc'.equivalent)

/-- Change the input by an equivalence, retaining the same resolution terms. -/
theorem change_input (h : IsDerivedRightAdjointValue i n X H) (he : Y.IsEquivalent X) :
    IsDerivedRightAdjointValue i n Y H := by
  obtain ⟨I,J,⟨hi,a,ha,hinj,hr,ht⟩,hj,hc⟩ := h
  obtain ⟨e,he⟩ := he
  refine ⟨I,J,⟨hi, a.comp e.toLinearMap, ha.comp he, hinj.comp e.injective, ?_, ht⟩,hj,hc⟩
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hr]

end IsDerivedRightAdjointValue
end Langlands.Archimedean.HarishChandraPair

namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Archimedean.HarishChandraPair
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- The inclusion of the theta-stable parabolic pair directly into the ambient pair. -/
def standardMap : Q.parabolicPair.RelativePairHom R.harishChandraPair :=
  Q.zuckermanMap.comp Q.coinductionMap

theorem standardMap_isGeometric : Q.standardMap.IsGeometric :=
  Q.zuckermanMap_isGeometric.comp Q.coinductionMap_isGeometric

/-- A common realization of the two-stage construction and the derived composite. -/
theorem exists_standard_composite (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair) :
    ∃ H : ModuleRep.{v,u,max u v w} R.harishChandraPair,
      Q.IsStandardInduction W H ∧ IsDerivedRightAdjointValue Q.standardMap Q.degree
        (Q.standardInput W) H := by
  let V := Q.standardInput W
  let I := ModuleRep.injectiveResolution.{v,u,w} V
  have hi : I.IsInjectiveResolution V := ModuleRep.isInjectiveResolution.{v,u,w} V
  obtain ⟨J, hj⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{v,u,v,u,w}
    Q.coinductionMap_isGeometric I
  obtain ⟨D, hd⟩ := ModuleCochainComplex.exists_rightAdjointComplex.{v,u,v,u,w}
    Q.zuckermanMap_isGeometric J
  have hc := Coinduced.isRightAdjointValue.{u,v,max v w} Q V
  have hz := coinductionZeroCohomology _ _ _ _ I J hc hi hj
  have ht (n : ℕ) : LinearMap.range (J.d n) = LinearMap.ker (J.d (n+1)) := by
    obtain ⟨_, _, _, _, _, hex⟩ := hi
    exact coinduction_exact.{u,v,max v w} Q hj n (hex n)
  obtain ⟨h₁,h₂⟩ := coinductionDegreeZero _ _ _ _ _ _ _ _ _ Q.coinductionMap Q.zuckermanMap
    V _ _ I J D Q.degree hi hj ht hz hd (D.isCohomology Q.degree)
  exact ⟨_, ⟨V, Q.isDeterminantTwist_standardInput W, _, _, hc, h₁⟩, h₂⟩

theorem isStandardInduction_iff_derived
    (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair)
    (X : ModuleRep.{v,u,z} R.harishChandraPair) :
    Q.IsStandardInduction W X ↔
      IsDerivedRightAdjointValue Q.standardMap Q.degree (Q.standardInput W) X := by
  obtain ⟨H, hs, hd⟩ := exists_standard_composite.{u,v,w} Q W
  constructor
  · intro hx
    exact hd.of_equivalent (hs.equivalent hx ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩)
  · intro hx
    exact hs.of_equivalent (hd.equivalent hx)

end Langlands.RealReductive.VoganThetaParabolic
