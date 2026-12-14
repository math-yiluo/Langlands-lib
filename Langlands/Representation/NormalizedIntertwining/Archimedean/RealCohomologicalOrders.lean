import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSwapSpectrum
import Langlands.Representation.RealReductive.Vogan.DerivedComparison

/-! # Comparison of two cohomological realizations of shifted induction -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Langlands.Archimedean.HarishChandraPair
universe u v u' v' u'' v'' w w'
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {K'' : Type u''} [Group K''] [TopologicalSpace K'']
  {L'' : Type v''} [LieRing L''] [LieAlgebra ℂ L''] {R : HarishChandraPair K'' L''}
  {i : P.RelativePairHom Q} {j : Q.RelativePairHom R} {n : ℕ}
  {W W' : ModuleRep.{u,v,w} P} {X X' : ModuleRep.{u'',v'',w'} R}

/-- Inverse maps of the twisted coefficients give inverse intertwiners of any
realizations in the same degree, even with separate injective resolutions. -/
theorem IsCohomologicallyInducedFromTwist.compare
    (h : IsCohomologicallyInducedFromTwist i j n W X)
    (h' : IsCohomologicallyInducedFromTwist i j n W' X')
    {f : W.Space →ₗ[ℂ] W'.Space} {g : W'.Space →ₗ[ℂ] W.Space}
    (hf : W.Intertwines W' f) (hg : W'.Intertwines W g)
    (hgf : g.comp f = LinearMap.id) (hfg : f.comp g = LinearMap.id) :
    ∃ a : X.Space →ₗ[ℂ] X'.Space, X.Intertwines X' a ∧ Function.Bijective a := by
  obtain ⟨C,c,hc,hD⟩ := h
  obtain ⟨E,e,he,hF⟩ := h'
  obtain ⟨r,hr,her⟩ := hc.lift_intertwiner he hf
  obtain ⟨s,hs,hcs⟩ := he.lift_intertwiner hc hg
  have hsr : s.comp r = LinearMap.id := by
    apply hc.intertwiner_ext (hs.comp hr) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [← LinearMap.comp_assoc,hcs,LinearMap.comp_assoc,her,← LinearMap.comp_assoc,hgf]
    rfl
  have hrs : r.comp s = LinearMap.id := by
    apply he.intertwiner_ext (hr.comp hs) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    rw [← LinearMap.comp_assoc,her,LinearMap.comp_assoc,hcs,← LinearMap.comp_assoc,hfg]
    rfl
  obtain ⟨D⟩ := DerivedPresentation.nonempty hD
  obtain ⟨F⟩ := DerivedPresentation.nonempty hF
  obtain ⟨a,ha,hra⟩ := D.lifts F hr
  obtain ⟨b,_,hsb⟩ := F.lifts D hs
  have hba := hsb.comp hra
  have hab := hra.comp hsb
  rw [hsr] at hba
  rw [hrs] at hab
  have hl : Function.LeftInverse b a := fun x => LinearMap.congr_fun (hba.unique D.lifts_id) x
  have hr' : Function.RightInverse b a := fun x => LinearMap.congr_fun (hab.unique F.lifts_id) x
  exact ⟨a,ha,hl.injective,hr'.surjective⟩

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (x : Fin B.length → ℂ)
  (σ : Equiv.Perm (Fin B.length))
local notation "P" => permutedBlocks (B := B) σ π
local notation "y" => permutedParameter (B := B) σ x

/-- Both orders are obtained from isomorphic twisted coefficients on one
parabolic in the same cohomological degree. -/
def RealCohomologicalOrders : Prop :=
  ∃ (Q : VoganThetaParabolic (glReal N)) (j : ℕ) (D E : ModuleRep.{0,0,0} Q.parabolicPair)
    (f : D.Space →ₗ[ℂ] E.Space) (g : E.Space →ₗ[ℂ] D.Space),
    D.Intertwines E f ∧ E.Intertwines D g ∧ g.comp f = LinearMap.id ∧ f.comp g = LinearMap.id ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j D (realInducedPairModule P y) ∧
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap j E (realInducedPairModule π x)

/-- A bijection of the compact-finite induced function spaces. -/
def RealCohomologicalOrdersStatement : Prop :=
  RealCohomologicalOrders π x σ → ∃ f : InducedMap P y π x, Function.Bijective f.val

theorem realCohomologicalOrders : RealCohomologicalOrdersStatement π x σ := by
  rintro ⟨Q,j,D,E,f,g,hf,hg,hgf,hfg,hD,hE⟩
  obtain ⟨a,ha,hb⟩ := hD.compare hE hf hg hgf hfg
  exact ⟨⟨a,(realInducedPairModule_intertwines P y π x a).mp ha⟩,hb⟩

/-- Application to shifting both discrete parameters of a segment pair. -/
theorem realExteriorShiftAt_of_cohomologicalOrders {n k : Fin 2 → ℕ}
    (A J : Blocks ℝ (segmentBlockShape n k)) (z : Fin 2 → ℂ) {m M : ℕ} {lam : Fin M → ℂ}
    (h : RealCohomologicalOrders (B := segmentBlockShape n k) A z swapBlocks)
    (hshift : ∀ i : Fin 2, RealBlockExteriorShift (k i+1) m (A i) (J i))
    (hp : RealExteriorProjectionAt (k 0+1+(k 1+1)) m lam (realInducedPairModule A z)) :
    RealExteriorShiftAt (B := segmentBlockShape n k) J z swapBlocks (k 0+1+(k 1+1)) m lam := by
  obtain ⟨a,ha⟩ := realCohomologicalOrders A z swapBlocks h
  exact ⟨A,fun i => k i+1,Fin.sum_univ_two (fun i => k i+1),hshift,⟨a,ha.1⟩,hp⟩

#check RealCohomologicalOrdersStatement
end Langlands.NormalizedIntertwining.Archimedean
