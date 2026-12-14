import Langlands.Shimura.PEL.HarrisKottwitzTorsionLie
import Langlands.Shimura.PEL.HarrisKottwitzFieldLie
import Langlands.Geometry.FormalGroup.DieudonneTangentStatement
import Langlands.AbelianScheme.PDivisibleGroupFunctor

/-! # The tangent space of an abelian kernel tower over a field -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Scheme Langlands.Scheme.SectionPoint
open Langlands.AlgebraicGeometry.Picard AlgebraicGeometry.Scheme.Modules
open Langlands.Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace Langlands.Shimura.PEL.KottwitzPointCount
open HarrisTaylorCMWeilLevel AbelianScheme

-- The one-point sheaf argument of KernelLieSections, applied to the full evaluation map.
private theorem dualEval_bijective {S : Scheme} [Subsingleton S] (s : S) (M : S.Modules) :
    Function.Bijective (dualEval M ⊤) := by
  classical
  let N := Langlands.SchemeModule.structureModule S
  let E := localHomTopEquiv M N
  constructor
  · intro x y h
    apply E.injective
    apply AlgebraicGeometry.Scheme.Modules.hom_ext
    intro U
    ext z
    by_cases hs : s ∈ U
    · obtain rfl := eq_top_of_mem s hs
      exact LinearMap.congr_fun h z
    · have := subsingleton_of_notMem s hs
      exact Subsingleton.elim (α := Γ(S, U)) _ _
  · intro d
    let a (U : S.Opens) : M.val.obj (.op U) ⟶ N.val.obj (.op U) :=
      if h : U = ⊤ then h.symm ▸ (ModuleCat.ofHom d : M.val.obj (.op ⊤) ⟶ N.val.obj (.op ⊤)) else 0
    let φ : M ⟶ N := { val := {
      app := fun V => a V.unop
      naturality := by
        intro V W i
        ext z
        by_cases hs : s ∈ W.unop
        · have hv : V.unop = ⊤ := eq_top_of_mem s (leOfHom i.unop hs)
          have hw := eq_top_of_mem s hs
          obtain ⟨V⟩ := V
          obtain ⟨W⟩ := W
          change V = ⊤ at hv
          change W = ⊤ at hw
          subst V W
          rw [Subsingleton.elim i (𝟙 _)]
          simp
        · have := subsingleton_of_notMem s hs
          exact Subsingleton.elim (α := Γ(S, W.unop)) _ _ } }
    refine ⟨E.symm φ, ?_⟩
    ext z
    change a ⊤ z = d z
    simp [a]
    rfl

set_option quotPrecheck false
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
local notation "S" => Spec (CommRingCat.of k)
variable (B : AbelianScheme (Spec (.of k)))
local notation "G" => ((B.pDivisibleGroup p).inclusions.obj 1).toGrp
local notation "ι₁" => torsionι B.toGrp ((p ^ 1 : ℕ) : ℤ)

private def restrictionLie : Γ(GroupScheme.Lie G, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(B.Lie, ⊤) := by
  have h : Function.Bijective ((GroupScheme.lieMap ι₁).app ⊤) := by
    rw [pow_one]
    exact torsion_lieMap_bijective B.toGrp p
  exact LinearEquiv.ofBijective ((GroupScheme.lieMap ι₁).val.app (.op ⊤)).hom h

private def functional : Γ(B.Lie, ⊤) ≃ₗ[Γ(S, ⊤)]
    Module.Dual Γ(S, ⊤) Γ((GroupScheme.cotangentAtIdentity G), ⊤) := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact (restrictionLie p B).symm.trans (LinearEquiv.ofBijective (GroupScheme.lieEval G ⊤)
    (dualEval_bijective (show (Spec (.of k)) from IsLocalRing.closedPoint k) (GroupScheme.cotangentAtIdentity G)))

local notation "σ" => (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

private def towerFunctional : FieldLie k B →ₗ[k] Module.Dual k (B.pDivisibleGroup p).CotangentSpace where
  toFun x := {
    toFun := fun y => σ (functional p B x y)
    map_add' := fun y z => (congrArg σ (map_add (functional p B x) y z)).trans (map_add σ _ _)
    map_smul' := by
      intro c y
      let y' : Γ((GroupScheme.cotangentAtIdentity G), ⊤) := y
      change σ (functional p B x ((σ).symm c • y')) = c * σ (functional p B x y')
      rw [_root_.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
  map_add' x z := by
    ext y
    let x' : Γ(B.Lie, ⊤) := x
    let z' : Γ(B.Lie, ⊤) := z
    change σ (functional p B (x' + z') y) = σ (functional p B x' y) + σ (functional p B z' y)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c x := by
    ext y
    let x' : Γ(B.Lie, ⊤) := x
    change σ (functional p B ((σ).symm c • x') y) = c * σ (functional p B x' y)
    rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]

/-- The Lie space over the field is dual to the first level cotangent space. -/
def towerLie : FieldLie k B ≃ₗ[k] Module.Dual k (B.pDivisibleGroup p).CotangentSpace := by
  apply LinearEquiv.ofBijective (towerFunctional p B)
  constructor
  · intro x y h
    apply (functional p B).injective
    exact LinearMap.ext fun z => (σ).injective (LinearMap.congr_fun h z)
  · intro d
    let a : Module.Dual Γ(S, ⊤) Γ((GroupScheme.cotangentAtIdentity G), ⊤) := {
      toFun := fun y => (σ).symm (d y)
      map_add' := fun y z => (congrArg (σ).symm (map_add d y z)).trans (map_add (σ).symm _ _)
      map_smul' := by
        intro c y
        let y' : (B.pDivisibleGroup p).CotangentSpace := y
        have h : (show (B.pDivisibleGroup p).CotangentSpace from c • y) = σ c • y' := by
          change c • y = (σ).symm (σ c) • y
          rw [RingEquiv.symm_apply_apply]
        change (σ).symm (d (c • y)) = c * (σ).symm (d y')
        refine (congrArg (σ).symm (congrArg d h)).trans ?_
        rw [_root_.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] }
    refine ⟨(functional p B).symm a, ?_⟩
    ext y
    change σ (functional p B ((functional p B).symm a) y) = d y
    rw [LinearEquiv.apply_symm_apply]
    exact RingEquiv.apply_symm_apply _ _

/-- A commuting square on Lie sheaves gives the dual cotangent square over the field. -/
theorem towerLie_map (f : B.Lie ⟶ B.Lie) (g : B.pDivisibleGroup p ⟶ B.pDivisibleGroup p)
    (h : CommGroupScheme.lieMap (g.app 1) ≫ GroupScheme.lieMap ι₁ =
      GroupScheme.lieMap ι₁ ≫ f) (x : FieldLie k B) (y : (B.pDivisibleGroup p).CotangentSpace) :
    towerLie p B (f.app ⊤ x) y = towerLie p B x (PDivisibleGroup.cotangentFunctor.map g.op y) := by
  let v := (restrictionLie p B).symm x
  have hv : (restrictionLie p B).symm (f.app ⊤ x) =
      (CommGroupScheme.lieMap (g.app 1)).app ⊤ v := by
    apply (restrictionLie p B).injective
    rw [LinearEquiv.apply_symm_apply]
    have he := congrArg (fun u => (AlgebraicGeometry.Scheme.Modules.Hom.app u ⊤) v) h
    change restrictionLie p B ((CommGroupScheme.lieMap (g.app 1)).app ⊤ v) =
      f.app ⊤ (restrictionLie p B ((restrictionLie p B).symm x)) at he
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm
  change σ (GroupScheme.lieEval G ⊤ ((restrictionLie p B).symm (f.app ⊤ x)) y) = _
  rw [hv]
  exact congrArg σ (GroupScheme.lieMap_eval (CommGroupScheme.groupHom (g.app 1)) ⊤ v y)

theorem towerLie_integral (f : B ⟶ B) (x : FieldLie k B)
    (y : (B.pDivisibleGroup p).CotangentSpace) :
    towerLie p B ((AbelianScheme.lieMap f).app ⊤ x) y = towerLie p B x
      (PDivisibleGroup.cotangentFunctor.map ((pDivisibleGroupFunctor (.of k) p).map f).op y) := by
  apply towerLie_map
  exact (GroupScheme.lieMap_comp _ _).symm.trans
    ((congrArg GroupScheme.lieMap (torsionMap_ι (AbelianScheme.groupHom f) ((p ^ 1 : ℕ) : ℤ))).trans
      (GroupScheme.lieMap_comp _ _))

end Langlands.Shimura.PEL.KottwitzPointCount
