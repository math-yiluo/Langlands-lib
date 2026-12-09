import Langlands.AbelianScheme.Tate.FiniteTransport
import Langlands.AbelianScheme.Tate.FixedTorsionRationalPoints
import Langlands.AbelianScheme.Tate.TestScheme
import Langlands.AlgebraicGeometry.FiniteEtale.TestFixedFiberEquivalence

/-! # Finite torsion sections and their geometric values -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.AbelianScheme.Tate

open Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (hs : ∀ Y : Cover S, Finite (Fiber s Y))
    (htor : TorsionFiniteEtaleStatement.{u}) (B : AbelianScheme S)
    (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))

local notation "GlobalLevel" => GroupScheme.Tate.Level B.toGrp (Over.mk (𝟙 S)) n
local notation "FibreLevel" => GroupScheme.Tate.Level B.toGrp (Over.mk s) n
local notation "res" => GroupScheme.Tate.levelRestrict B.toGrp (basePoint s) n
local notation "ρ" => levelMonodromy s hs htor B n hn hu

/-- The subgroup of geometric torsion fixed by all finite étale monodromy. -/
def fixedLevel : AddSubgroup FibreLevel where
  carrier := {x | ∀ g : FundamentalGroup s hs, ρ g x = x}
  zero_mem' := fun g => map_zero (ρ g)
  add_mem' {x y} hx hy g :=
    (_root_.map_add (ρ g) x y).trans (congrArg₂ (· + ·) (hx g) (hy g))
  neg_mem' {x} hx g := (map_neg (ρ g) x).trans (congrArg Neg.neg (hx g))

/-- The two geometric values of a global torsion section are related by finite étale
path transport. -/
theorem levelRestrict_alongPath {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω') ⟶ S}
    {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
    (γ : fiberFunctor s hs ≅ fiberFunctor t ht) (v : GlobalLevel) :
    GroupScheme.Tate.levelRestrict B.toGrp (basePoint t) n v =
      levelTransport htor B n hn hu γ (res v) := by
  let I : Cover S := cover (𝟙 S)
  let Z := torsionCover htor B n hn hu
  let kS := GroupScheme.Tate.kernelLevelEquiv B.toGrp (Over.mk (𝟙 S)) n
  let kt := GroupScheme.Tate.kernelLevelEquiv B.toGrp (Over.mk t) n
  obtain ⟨f, rfl⟩ := kS.surjective v
  let c : I ⟶ Z := ObjectProperty.homMk f.toMul
  have hi : γ.hom.app I (basePoint s) = basePoint t := eq_basePoint t _
  have hc := ConcreteCategory.congr_hom (γ.hom.naturality c) (basePoint s)
  change γ.hom.app Z (basePoint s ≫ f.toMul) =
    (γ.hom.app I (basePoint s) : Fiber t I) ≫ f.toMul at hc
  rw [hi] at hc
  rw [show res (kS f) = _ from GroupScheme.Tate.levelRestrict_kernelLevelEquiv _ _ _ _,
    levelTransport_kernel]
  exact (GroupScheme.Tate.levelRestrict_kernelLevelEquiv B.toGrp (basePoint t) n f).trans
    (congrArg (fun z : Fiber t Z => kt (Additive.ofMul z)) hc.symm)

variable [ConnectedSpace S] [IsLocallyNoetherian S] [IsAlgClosed Ω]

/-- Restriction to one geometric point identifies global torsion sections with
the monodromy-fixed subgroup over a connected locally Noetherian base. -/
def levelSectionsEquiv : GlobalLevel ≃+ fixedLevel s hs htor B n hn hu := by
  let Z := torsionCover htor B n hn hu
  let e := testHomFixedFiberEquiv (𝟙 S) s s (Category.comp_id s) hs hs Z
  let ks := GroupScheme.Tate.kernelLevelEquiv B.toGrp (Over.mk s) n
  let kS := GroupScheme.Tate.kernelLevelEquiv B.toGrp (Over.mk (𝟙 S)) n
  have he (f : Over.mk (𝟙 S) ⟶ Z.obj) : (e f).val = basePoint s ≫ f := by
    apply Over.OverMorphism.ext
    exact testHomFixedFiberEquiv_apply (𝟙 S) s s (Category.comp_id s) hs hs Z f
  have hr (f : Over.mk (𝟙 S) ⟶ Z.obj) :
      res (kS (Additive.ofMul f)) = ks (Additive.ofMul (e f).val) :=
    (GroupScheme.Tate.levelRestrict_kernelLevelEquiv B.toGrp (basePoint s) n
      (Additive.ofMul f)).trans (congrArg (fun z => ks (Additive.ofMul z)) (he f).symm)
  have hfix (v : GlobalLevel) : res v ∈ fixedLevel s hs htor B n hn hu := by
    obtain ⟨f, rfl⟩ := kS.surjective v
    intro g
    rw [show res (kS f) = ks (Additive.ofMul (e f.toMul).val) from hr f.toMul]
    rw [levelMonodromy_kernel]
    apply congrArg (fun z : Fiber s Z => ks (Additive.ofMul z))
    have hf := (e f.toMul).property g
    have hg := DFunLike.congr_fun (fundamentalGroupMap_id s (Category.comp_id s) hs) g
    rwa [hg] at hf
  let r := (res).codRestrict (fixedLevel s hs htor B n hn hu) hfix
  refine AddEquiv.ofBijective r ⟨?_, ?_⟩
  · intro v w h
    obtain ⟨f, rfl⟩ := kS.surjective v
    obtain ⟨f', rfl⟩ := kS.surjective w
    have h' := (hr f.toMul).symm.trans ((congrArg Subtype.val h).trans (hr f'.toMul))
    have heq : e f.toMul = e f'.toMul := Subtype.ext (ks.injective h')
    exact congrArg (fun z => kS (Additive.ofMul z)) (e.injective heq)
  · intro v
    let z : Fiber s Z := (ks.symm v.val).toMul
    have hz (g : FundamentalGroup s hs) : g • z = z := by
      have h := kernelPoint_levelMonodromy s hs htor B n hn hu g v.val
      have hv : ρ g v.val = v.val := v.property g
      rw [hv] at h
      exact h.symm
    let y := (⟨z, fun g => hz (fundamentalGroupMap (𝟙 S) s s
      (Category.comp_id s) hs hs g)⟩ : {y : Fiber s Z //
        ∀ g : FundamentalGroup s hs,
          fundamentalGroupMap (𝟙 S) s s (Category.comp_id s) hs hs g • y = y})
    let f := e.symm y
    refine ⟨kS (Additive.ofMul f), Subtype.ext ?_⟩
    exact (hr f).trans ((congrArg (fun q => ks (Additive.ofMul q))
      (congrArg Subtype.val (e.apply_symm_apply y))).trans (ks.apply_symm_apply v.val))

@[simp] theorem levelSectionsEquiv_apply (v : GlobalLevel) :
    (levelSectionsEquiv s hs htor B n hn hu v).val = res v := rfl

@[simp] theorem levelSectionsEquiv_symm_restrict (v : fixedLevel s hs htor B n hn hu) :
    res ((levelSectionsEquiv s hs htor B n hn hu).symm v) = v.val :=
  congrArg Subtype.val ((levelSectionsEquiv s hs htor B n hn hu).apply_symm_apply v)

#print axioms fixedLevel
#print axioms levelRestrict_alongPath
#print axioms levelSectionsEquiv
#print axioms levelSectionsEquiv_apply
#print axioms levelSectionsEquiv_symm_restrict

end Langlands.AbelianScheme.Tate
