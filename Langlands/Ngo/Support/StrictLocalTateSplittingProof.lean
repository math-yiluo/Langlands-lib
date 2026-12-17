import Langlands.Ngo.Support.StrictLocalTateSplitting
import Langlands.Ngo.Support.GeometricTateSpecializationProof
import Langlands.AlgebraicGeometry.CondensedQbarGaloisProof

/-! # A fixed abelian Tate summand from specialization by sections -/

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing
open CategoryTheory.Limits hiding kernel
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme Langlands.AlgebraicGeometry

namespace TateSplitting

/-- An isometric action descends uniquely along a split quotient by the radical. -/
private theorem descend {F Γ W B : Type*} [Field F] [Group Γ]
    [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    (r : W →ₗ[F] B) (j : B →ₗ[F] W) (hj : r.comp j = LinearMap.id)
    (η : LinearMap.BilinForm F W) (hker : LinearMap.ker η = LinearMap.ker r)
    (ρ : Representation F Γ W) (hρ : ∀ g x y, η (ρ g x) (ρ g y) = η x y) :
    ∃! τ : Representation F Γ B, ∀ g x, r (ρ g x) = τ g (r x) := by
  have hr (x : B) : r (j x) = x := DFunLike.congr_fun hj x
  have stable (g : Γ) (x : W) (hx : r x = 0) : r (ρ g x) = 0 := by
    rw [← LinearMap.mem_ker, ← hker, LinearMap.mem_ker] at hx ⊢
    ext y
    obtain ⟨y, rfl⟩ := (ρ.apply_bijective g).surjective y
    rw [hρ, hx]
    rfl
  let T (g : Γ) : Module.End F B := (r.comp (ρ g)).comp j
  have heq (g : Γ) (x : W) : r (ρ g x) = T g (r x) := by
    change r (ρ g x) = r (ρ g (j (r x)))
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    exact stable g _ (by rw [map_sub, hr, sub_self])
  let τ : Representation F Γ B :=
    { toFun := T
      map_one' := by
        ext x
        change r (ρ 1 (j x)) = x
        rw [map_one, Module.End.one_apply, hr]
      map_mul' := by
        intro g h
        ext x
        change r (ρ (g * h) (j x)) = T g (r (ρ h (j x)))
        rw [map_mul, Module.End.mul_apply, ← heq] }
  refine ⟨τ, heq, ?_⟩
  intro τ' hτ'
  apply MonoidHom.ext
  intro g
  ext x
  exact ((hτ' g (j x)).trans (congrArg (τ' g) (hr x))).symm

/-- Descend the action on the general Tate space and use the stable complement. -/
private theorem geometric {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    {ℓ : ℕ} [Fact ℓ.Prime] (hk : (ℓ : k) ≠ 0) (hK : (ℓ : K) ≠ 0)
    {G : CommGroupScheme (Spec (.of k))} {H : CommGroupScheme (Spec (.of K))} {d : ℕ}
    (hd : SmoothOfRelativeDimension d G.X.hom) (hc : ConnectedSpace G.X.left)
    (hd' : SmoothOfRelativeDimension d H.X.hom) (hc' : ConnectedSpace H.X.left)
    {A : AbelianScheme (Spec (.of k))} {q : G ⟶ A.toCommGroupScheme}
    {D : AbelianScheme (Spec (.of K))} {r : H ⟶ D.toCommGroupScheme}
    (hq : IsGeometricChevalleyQuotient G A q) (hr : IsGeometricChevalleyQuotient H D r)
    {ω : LinearMap.BilinForm (PadicAlgCl ℓ) (G.TateSpace ℓ)}
    {η : LinearMap.BilinForm (PadicAlgCl ℓ) (H.TateSpace ℓ)}
    (hω : IsTatePolarizationAt ℓ A q ω) (hη : IsTatePolarizationAt ℓ D r η)
    (σ : G.TateSpace ℓ →ₗ[PadicAlgCl ℓ] H.TateSpace ℓ)
    (hσ : ∀ x y, η (σ x) (σ y) = ω x y)
    {Γ : Type v} [Group Γ] (ρ : Representation (PadicAlgCl ℓ) Γ (H.TateSpace ℓ))
    (hρ : ∀ g x y, η (ρ g x) (ρ g y) = η x y) (hf : ∀ g x, ρ g (σ x) = σ x) :
    HasFixedSplitTateImage (tateSpaceMap ℓ q) (tateSpaceMap ℓ r) σ ρ := by
  have hG : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d _
  have hH : Smooth H.X.hom := SmoothOfRelativeDimension.smooth d _
  obtain ⟨-, a, -, -, ha, -⟩ := (chevalleyDimensionFormula k G d hd
    (GroupScheme.quasiCompact_of_smooth_connected G.toGrp) hc).2 A q hq
  obtain ⟨-, b, -, -, hb, -⟩ := (chevalleyDimensionFormula K H d hd'
    (GroupScheme.quasiCompact_of_smooth_connected H.toGrp) hc').2 D r hr
  obtain ⟨-, -, -, hβ, -⟩ := geometricChevalleyTate k ℓ hk G d hd hc A a ha q hq
  obtain ⟨-, he, -, ⟨j, hj⟩, -⟩ := geometricChevalleyTate K ℓ hK H d hd' hc' D b hb r hr
  have hker : LinearMap.ker η = LinearMap.ker (tateSpaceMap ℓ r) := by
    rw [hη.2, LinearMap.exact_iff.mp he]
  refine ⟨hβ, descend _ j hj η hker ρ hρ, ?_⟩
  intro τ hτ β hsec i
  obtain ⟨hi, U, hU, hinv⟩ := (geometricTateSpecialization.{u,v} k K ℓ hk hK G H d hd hc hd' hc'
    A q D r hq hr ω η hω hη σ hσ).2 β hsec
  refine ⟨hi, ?_, U, hU, hinv Γ ρ τ hρ hτ hf⟩
  intro g x
  change τ g (tateSpaceMap ℓ r (σ (β x))) = tateSpaceMap ℓ r (σ (β x))
  rw [← hτ, hf]

/-- Transfer a fixed specialization image and two isometry identities to the
geometric Tate spaces. -/
private theorem fibers {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] {s t : X}
    {f : residueProEtalePoint X s ⟶ residueProEtalePoint X t} {α : fiber ℓ X t ⟶ fiber ℓ X s}
    (hα : TransportsGeometricGerms ℓ X s t f α)
    (hfixed : ∀ (M : Modules ℓ X) ρ, IsCondensedQbarGaloisAction ℓ X s M ρ →
      ∀ g v, ρ g (α.app M v) = α.app M v) : SplitsAbelianTateFibers ℓ X s t α := by
  intro P d hd hc ht hs G H A q D r hq hr M b hb B C hB hC e e' hω hη ρ hρ
  have hsmooth (x : X) : SmoothOfRelativeDimension d
      ((CommGroupScheme.baseChange (GroupScheme.geometricPoint X x)).obj P).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd P.X.hom (GroupScheme.geometricPoint X x)))
  have hconn (x : X) : ConnectedSpace
      ((CommGroupScheme.baseChange (GroupScheme.geometricPoint X x)).obj P).X.left :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := P.X.hom))
      _ (GroupScheme.geometricPoint X x)
  have heq := (condensedQbarPairing ℓ X M b hb).2.2 s t f α hα C B hC hB
  have hinv := ((condensedQbarGalois ℓ).1 X s).2.2 M b hb C ρ hC hρ
  let σ := e'.symm.toLinearMap.comp ((α.app M).hom.comp e.toLinearMap)
  let π := (e'.symm.conjAlgEquiv (PadicAlgCl ℓ)).toMonoidHom.comp ρ
  refine geometric ht hs (hsmooth t) (hconn t) (hsmooth s) (hconn s) hq hr hω hη σ ?_ π ?_ ?_
  · intro x y
    change C (e' (e'.symm (α.app M (e x)))) (e' (e'.symm (α.app M (e y)))) = B (e x) (e y)
    rw [e'.apply_symm_apply, e'.apply_symm_apply, heq]
  · intro g x y
    change C (e' (e'.symm (ρ g (e' x)))) (e' (e'.symm (ρ g (e' y)))) = C (e' x) (e' y)
    rw [e'.apply_symm_apply, e'.apply_symm_apply, hinv]
  · intro g x
    change e'.symm (ρ g (e' (e'.symm (α.app M (e x))))) = e'.symm (α.app M (e x))
    rw [e'.apply_symm_apply, hfixed M ρ hρ]

/-- Apply the fixed image property before instantiating the base and its closed point. -/
private theorem specialize (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (s t : X)
    (h : ∃ f, IsSectionSpecialization X s t f) :
    ∃ (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), IsSectionSpecialization X s t f ∧
        TransportsGeometricGerms ℓ X s t f α ∧ SplitsAbelianTateFibers ℓ X s t α := by
  obtain ⟨f, α, hf, hα, hfixed⟩ := FiberGalois.specialize ℓ s t h
  exact ⟨f, α, hf, hα, fibers hα hfixed⟩

end TateSplitting

/-- One specialization by sections gives a fixed abelian summand for every
compatible pair of polarized fibre identifications and every homological lift. -/
theorem strictLocalTateSplitting : StrictLocalTateSplittingStatement.{u} :=
  fun ℓ _ R _ _ _ s => TateSplitting.specialize ℓ (Spec (.of R)) s (closedPoint R)
    (FiberGalois.section_specialization R s (closedPoint R) rfl)

end Langlands.Ngo.Support
