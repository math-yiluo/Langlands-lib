import Langlands.Endoscopy.Weighted.FacetNilpotentContraction
import Langlands.Endoscopy.Weighted.FacetSplitChart
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Testing contraction in an ambient split chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SplitChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "BC" => GroupScheme.baseChange (algebraBaseMap k kbar)
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

attribute [local instance] Facet.splitAffineBaseChange

variable {S : SplitChart R k} {M : SplitChart W k} {h : R ⊆ W} {j : S.G ⟶ M.G}

/-- Evaluate the ambient differential after inserting zero coordinates at the
missing roots. A nilpotent value gives a cocharacter in the smaller group. -/
theorem Restricts.contraction_of_nilpotent (hj : M.Restricts S h j)
    {N : ℕ} (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    {n : ℕ} (ρ : MatrixRepresentation (extG M.G) (Fin n))
    (hρ : Function.Injective (ρ.kernelDifferential kbar))
    (Y : ToralPoint D kbar) (z : R → kbar)
    (hn : IsNilpotent (ρ.kernelDifferential kbar
      ((Lie.kernelBaseChangeLinearEquiv k kbar M.G kbar).symm
        (M.expand (Y, insertRoots h z))))) :
    ∃ ν : (Gm (Spec (CommRingCat.of kbar))).toGrp ⟶ extG S.G,
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (Y, z)) ∈
        Geometry.Building.cocharacterPositiveLie ν := by
  let : LocallyOfFiniteType (extG S.G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd S.G.X.hom (algebraBaseMap k kbar))
    infer_instance
  have : Mono j.hom.hom := hj.closed.mono_overHom
  have hchar : ringChar kbar = ringChar k := ringChar.eq _ _
  have hg' : WaldspurgerGood N (ringChar kbar) := hchar.symm ▸ hg
  have hr' : Module.finrank ℤ (characterLattice S.p.toSplitPinning.torus) ≤ N :=
    S.L.weight.finrank_eq.symm.trans_le hr
  let e := Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar
  let f := Lie.kernelBaseChangeLinearEquiv k kbar M.G kbar
  let φ := Lie.targetMapLinear ((BC).map j) kbar
  have hφ (X) : f (φ X) = Lie.targetMapLinear j kbar (e X) :=
    Lie.kernelBaseChangeLinearEquiv_target (k := k) (K := kbar) kbar j X
  have hi : Function.Injective φ := by
    intro x y hxy
    apply e.injective
    apply Lie.targetMapLinear_injective j kbar
    rw [← hφ, ← hφ, hxy]
  have hp (X) : (ρ.restrict ((BC).map j)).kernelDifferential kbar X =
      ρ.kernelDifferential kbar (φ X) :=
    ρ.tangentMatrix_restrict _ X.toMul
  apply NilpotentContraction.of_nilpotent_differential S.p.toSplitPinning hg' hr'
    (ρ.restrict ((BC).map j))
  · intro x y hxy
    rw [hp, hp] at hxy
    exact hi (hρ hxy)
  · have he : φ (e.symm (S.expand (Y, z))) = f.symm (M.expand (Y, insertRoots h z)) := by
      apply f.injective
      rw [hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hj.expand]
    rw [hp, he]
    exact hn

end Langlands.Endoscopy.Weighted.Facet.SplitChart
