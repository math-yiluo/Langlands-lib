import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyParity

/-! # Galois invariance of the origin of a compatible pinning -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ChevalleyOrigin

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k ℓ G)

local notation "G_ℓ" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k ℓ)) G
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.torus
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange
  (algebraBaseMap k ℓ)) P.inclusion

private instance fixedAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k ℓ))
  infer_instance

variable (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
  [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left]

/-- In a split apartment for a Galois-invariant order, the Chevalley origin of a
Galois-compatible pinning is fixed by coefficient conjugation. -/
theorem origin_galoisFixed (hG : IsConnectedReductive G_ℓ)
    (hT : IsSplitTorus (T_ℓ).toGrp) (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (hω : ∀ (σ : ℓ ≃ₐ[k] ℓ) (c : ℓˣ),
      IntegerValuation.order vℓ (Units.map σ.toMonoidHom c) = IntegerValuation.order vℓ c)
    (σ : ℓ ≃ₐ[k] ℓ) :
    RootFunctionFamily.galoisAction k ℓ P.torus G σ (origin P vℓ hv hG hT ht D).val =
      (origin P vℓ hv hG hT ht D).val := by
  have hadd (x y : ℓˣ) :
      IntegerValuation.order vℓ (x * y) =
        IntegerValuation.order vℓ x + IntegerValuation.order vℓ y := by
    unfold IntegerValuation.order
    rw [map_mul, toAdd_mul, Int.cast_add]
  have hD := KPApartmentData.galoisStable_of_isSplitTorus k ℓ (T := P.torus) P.inclusion
    hG hT ht hadd hω D
  let o := origin P vℓ hv hG hT ht D
  obtain ⟨w, hw⟩ := D.equipollent_of_mem o.mem (hD σ o.val o.mem)
  have hsimple (a : P.pinning.base.support) :
      eval T_ℓ (characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)) w = 0 := by
    let χ := characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)
    let X : rationalPoints G_ℓ := (P.rootMaps a).toRootParametrization.rationalPoint 1
    have h := congrArg (fun φ : RootFunctionFamily T_ℓ G_ℓ => φ χ X) hw.symm
    change (w +ᵥ o.val) χ X = RootFunctionFamily.galoisAction k ℓ P.torus G σ o.val χ X at h
    dsimp only [o, χ, X] at h
    rw [RootFunctionFamily.galoisAction_apply, ← P.action_root σ⁻¹ a,
      SplitPinning.RootMapsGaloisCompatible.rationalPoint k ℓ P.rootMaps_compatible σ⁻¹ a 1,
      map_one, RootFunctionFamily.vadd_apply, origin_simpleRoot, origin_simpleRoot,
      AddValuation.map_one, zero_add] at h
    exact WithTop.coe_injective (h.trans WithTop.coe_zero.symm)
  let transport := (characterLattice.congr P.torusIso).toAddMonoidHom
  let rootEval : characterLattice P.pinning.torus →+ ℝ :=
    { toFun := fun a => eval T_ℓ (transport a) w
      map_zero' := by rw [transport.map_zero, eval_zero_char]
      map_add' := fun a b => by rw [transport.map_add, eval_add_char] }
  have hspan : Submodule.span ℤ (P.pinning.rootDatum.root '' P.pinning.base.support) ≤
      LinearMap.ker rootEval.toIntLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact LinearMap.mem_ker.2 (hsimple ⟨a, ha⟩)
  have hann : w ∈ rootAnnihilator (S := T_ℓ) t_ℓ := by
    refine mem_rootAnnihilator.2 fun χ hχ => ?_
    obtain ⟨j, rfl⟩ := mem_range_root_of_mem_relativeRoots (T := T_ℓ) t_ℓ
      (isRootDatumOf_transport P) hχ
    exact LinearMap.mem_ker.1 (hspan (P.pinning.base.root_mem_span_int j))
  exact hw.trans (o.isValuation.vadd_eq_self_iff.2 hann)

end Langlands.Geometry.Building.ChevalleyOrigin
