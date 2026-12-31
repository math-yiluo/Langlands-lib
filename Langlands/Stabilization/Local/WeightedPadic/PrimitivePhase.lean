import Langlands.Stabilization.Local.WeightedPadic.PrimitiveKernel
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationInputs
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof
import Langlands.Group.UnitaryCharacterExtension
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.ConstituentSupport

/-! # Extension of phases and twist classes of constituents -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Schwartz.TorusCoordinates
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem phase_exists (hΛ : FullLattice Λ) (ψ : Multiplicative Λ →* ℂˣ)
    (hu : ∀ x, ‖(ψ x : ℂ)‖ = 1) : ∃ t : RealTorus Λ, ∀ x : Λ,
      phase x t = (ψ (Multiplicative.ofAdd x) : ℂ) := by
  obtain ⟨n,b,hb⟩ := hΛ
  let a (j : Fin n) : Λ := ⟨b j, (mem_iff hb).mpr (Submodule.subset_span ⟨j,rfl⟩)⟩
  let w (j : Fin n) := Group.UnitaryCharacterExtension.toCircle ψ hu (Multiplicative.ofAdd (a j))
  obtain ⟨t,ht⟩ := (torusHomeo hb).surjective w
  let l : Additive (Multiplicative Λ) →+ Λ := AddMonoidHom.id Λ
  let f := (heightCharacter l t).toAdditive
  let g := ψ.toAdditive
  have he (j : Fin n) : f (a j) = g (a j) := by
    apply Additive.toMul.injective
    apply Units.ext
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun ht j)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨m,hm⟩ := exists_latticeVec hb x.property
  have hx : x = ∑ j, m j • a j := by
    apply Subtype.ext
    rw [← hm, latticeVec]
    change _ = Λ.subtype (∑ j, m j • a j)
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    rfl
  have hg : f x = g x := by simp only [hx, map_sum, map_zsmul, he]
  exact congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) hg

/-- The character of the ambient group at a point of the imaginary parameter torus. -/
def ambientCharacter (X : SourceSpace F) (d : Weighted.HeightImage X.α ≃+ Λ)
    (t : RealTorus Λ) : rationalPoints X.G →* ℂˣ :=
  heightCharacter (heightCoordinates (Weighted.twistedHeight X.α) d 0).linear t

theorem exists_ambientCharacter (X : SourceSpace F) (d : Weighted.HeightImage X.α ≃+ Λ)
    (hΛ : FullLattice Λ) (A : MW.ParabolicPair X.G) (ξ ζ : rationalPoints A.M →* ℂˣ)
    (hξ : ∀ m, ‖(ξ m : ℂ)‖ = 1) (hζ : ∀ m, ‖(ζ m : ℂ)‖ = 1)
    (he : ξ.comp (supportHeight A X.α).ker.subtype = ζ.comp (supportHeight A X.α).ker.subtype) :
    ∃ t : RealTorus Λ, ∀ m, ambientCharacter X d t (rationalPoints.map A.m m) * ξ m = ζ m := by
  let D := Multiplicative Λ
  let v := (d.toMultiplicative.toMonoidHom).comp (supportHeight A X.α)
  have hu (m : rationalPoints A.M) : ‖((ζ / ξ) m : ℂ)‖ = 1 := by
    simp [hξ, hζ]
  have hk (m : rationalPoints A.M) (hm : v m ∈ (1 : rationalPoints A.M →* D).range) :
      (ζ / ξ) m = 1 := by
    obtain ⟨y,hy⟩ := hm
    have h : m ∈ (supportHeight A X.α).ker := by
      apply MonoidHom.mem_ker.mpr
      apply d.toMultiplicative.injective
      rw [map_one]; exact hy.symm
    exact div_eq_one.mpr (DFunLike.congr_fun he ⟨m,h⟩).symm
  obtain ⟨ψ,hψ,_,h⟩ := Group.UnitaryCharacterExtension.exists_unitary_extension
    (1 : rationalPoints A.M →* D) v (ζ / ξ) hu hk
  obtain ⟨t,ht⟩ := phase_exists hΛ ψ hψ
  refine ⟨t,fun m => eq_div_iff_mul_eq'.mp ?_⟩
  change ambientCharacter X d t (rationalPoints.map A.m m) = (ζ / ξ) m
  rw [← h m]
  exact Units.ext (ht (v m).toAdd)

/-- For an irreducible pair, every ordinary equivalence with another action
satisfying the same twisting equation respects the origins up to a scalar. -/
theorem origin_scalar (τ : TemperedOmega.{u} X) (hi : τ.π.IsIrreducible)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (rationalPoints X.G) V)
    (e : τ.π.representation.Equiv ρ) (B : V ≃ₗ[ℂ] V)
    (hb : ∀ g v, ρ (rationalPoints.mapEquiv X.α g) (B v) = (X.D.ω g : ℂ) • B (ρ g v)) :
    ∃ c : ℂˣ, ∀ v, e (τ.A v) = (c : ℂ) • B (e v) := by
  let f := e.toLinearEquiv
  let L := (τ.A.trans f).trans (B.symm.trans f.symm)
  have hl (v : τ.π) : B (f (L v)) = f (τ.A v) := by
    change B (f (f.symm (B.symm (f (τ.A v))))) = _
    rw [f.apply_symm_apply, B.apply_symm_apply]
  have he (g : rationalPoints X.G) (v : τ.π) : f (τ.π.representation g v) = ρ g (f v) :=
    e.toIntertwiningMap.isIntertwining _ _ g v
  let T : τ.π.representation.IntertwiningMap τ.π.representation :=
    ⟨L.toLinearMap, fun g => by
      ext v
      change L (τ.π.representation g v) = τ.π.representation g (L v)
      apply f.injective
      apply B.injective
      apply smul_right_injective _ (X.D.ω g).ne_zero
      dsimp only
      rw [hl, ← map_smul, ← τ.intertwines, he, he, ← hb, hl]⟩
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism _ τ.admissible hi T
  have h (v : τ.π) : L v = c • v := congrArg (fun t => t v) hc
  have hn : c ≠ 0 := by
    have : Nontrivial τ.π := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints X.G))
      τ.π.representation.asModule
    obtain ⟨v,hv⟩ := exists_ne (0 : τ.π)
    intro h0
    exact hv (L.injective (by rw [h, h0, zero_smul, map_zero]))
  refine ⟨Units.mk0 c hn,fun v => ?_⟩
  change f (τ.A v) = c • B (f v)
  rw [← hl, h, map_smul, map_smul]

variable (d : Weighted.HeightImage X.α ≃+ Λ)

private theorem class_subset {τ σ : TemperedOmega.{u} X} (hi : τ.π.IsIrreducible)
    (e : τ.π.representation.Equiv σ.π.representation) : twistClass d τ ⊆ twistClass d σ := by
  obtain ⟨c,hc⟩ := origin_scalar τ hi _ e σ.A σ.intertwines
  rintro δ ⟨t,f,a,hf,ha⟩
  refine ⟨t, f.trans e.toLinearEquiv, a * c, fun g v => ?_, fun v => ?_⟩
  · rw [LinearEquiv.trans_apply, hf, map_smul, LinearEquiv.trans_apply]
    exact congrArg (fun x : σ.π => phase (d ((Weighted.twistedHeight X.α).height g)) t • x)
      (e.toIntertwiningMap.isIntertwining _ _ g (f v))
  · rw [LinearEquiv.trans_apply, ha, map_smul, LinearEquiv.trans_apply, Units.val_mul, mul_smul]
    exact congrArg (fun x : σ.π => (a : ℂ) • x) (hc (f v))

theorem twistClass_imaginary (τ : TemperedOmega.{u} X) (t : RealTorus Λ) :
    twistClass d (τ.imaginaryTwist d t) = twistClass d τ := by
  have ha (s : RealTorus Λ) (g : rationalPoints X.G) (v : τ.π) :
      phase (d ((Weighted.twistedHeight X.α).height g)) s • (τ.imaginaryTwist d t).π.representation g v =
      phase (d ((Weighted.twistedHeight X.α).height g)) (s+t) • τ.π.representation g v := by
    rw [TemperedOmega.imaginaryTwist_apply, phase_add, mul_smul]
  apply Set.Subset.antisymm
  · rintro δ ⟨s,e,c,he,hc⟩
    refine ⟨s + t,e,c,fun g v => ?_,hc⟩
    exact (he g v).trans (ha s g (e v))
  · rintro δ ⟨s,e,c,he,hc⟩
    refine ⟨s - t,e,c,fun g v => ?_,hc⟩
    have h := ha (s-t) g (e v)
    rw [sub_add_cancel] at h
    exact (he g v).trans h.symm

/-- A single finite-length representation receives imaginary twists of only
finitely many twist classes of irreducible pairs as subquotients. -/
theorem finite_twistClass {I : Type*} (τ : I → TemperedOmega.{u} X)
    (hi : ∀ i, (τ i).π.IsIrreducible) (R : SmoothRep.{0,0,u} ℂ (rationalPoints X.G))
    (hR : R.HasFiniteLength)
    (h : ∀ i, ∃ t : RealTorus Λ, ((τ i).imaginaryTwist d t).π.IsSubquotient R) :
    (Set.range fun i => twistClass d (τ i)).Finite := by
  obtain ⟨r,s,hs⟩ := MultiplicityAdditivityProof.exists_series hR
  choose t ht using h
  let σ (i : I) := (τ i).imaginaryTwist d (t i)
  have hi' (i : I) : (σ i).π.IsIrreducible :=
    TemperedOmega.imaginaryTwist_irreducible d _ _ (hi i)
  have hm (i : I) : ∃ j : Fin r,
      Nonempty ((σ i).π.representation.Equiv (s.gradedRepresentation j).ρ) := by
    obtain ⟨S,U,⟨e⟩⟩ := ht i
    exact simpleSubquotientFactor ℂ _ R _ s hs (σ i).π S U (hi' i) ⟨SmoothRep.equivOfIso e⟩
  choose j hj using hm
  choose f hf using fun k : Set.range j => k.property
  apply (Set.finite_range (fun k => twistClass d (τ (f k)))).subset
  rintro _ ⟨i,rfl⟩
  let k : Set.range j := ⟨j i,i,rfl⟩
  refine ⟨k,?_⟩
  have ha := hj (f k)
  rw [show j (f k) = j i from hf k] at ha
  let e := ha.some.trans (hj i).some.symm
  dsimp only
  rw [← twistClass_imaginary d (τ (f k)) (t (f k)), ← twistClass_imaginary d (τ i) (t i)]
  exact Set.Subset.antisymm (class_subset d (hi' _) e) (class_subset d (hi' _) e.symm)

end Langlands.Stabilization.Local.WeightedPadic.Generation
