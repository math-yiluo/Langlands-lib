import Langlands.Ngo.Support.AffineDimensionSpecialization
import Langlands.Ngo.Support.GeometricTateSpecializationProof
import Langlands.AlgebraicGeometry.CondensedQbarPairingProof
import Langlands.AlgebraicGeometry.CondensedQbarSpecializationProof
import Langlands.Ngo.Support.DeltaRegularityProof

/-! # Comparing affine dimensions through a local coefficient pairing -/

universe u v

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding kernel

namespace Langlands.Ngo.Support

open GroupScheme AbelianScheme Langlands.AlgebraicGeometry

/-- Transfer the specialization inequality through the two fibre identifications. -/
private theorem compare_realizations {k K : Type u} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime] (hk : (ℓ : k) ≠ 0) (hK : (ℓ : K) ≠ 0)
    {G : CommGroupScheme (Spec (CommRingCat.of k))}
    {H : CommGroupScheme (Spec (CommRingCat.of K))} {d : ℕ}
    (hd : SmoothOfRelativeDimension d G.X.hom) (hc : ConnectedSpace G.X.left)
    (hd' : SmoothOfRelativeDimension d H.X.hom) (hc' : ConnectedSpace H.X.left)
    {V W : Type v} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {B : LinearMap.BilinForm (PadicAlgCl ℓ) V} {C : LinearMap.BilinForm (PadicAlgCl ℓ) W}
    (hB : RealizesTatePolarization ℓ G B) (hC : RealizesTatePolarization ℓ H C)
    (α : V →ₗ[PadicAlgCl ℓ] W) (hα : ∀ x y, C (α x) (α y) = B x y)
    {δ ε : ℕ} (hδ : HasAffineDimension G δ) (hε : HasAffineDimension H ε) : ε ≤ δ := by
  obtain ⟨A, q, hq, e, he⟩ := hB
  obtain ⟨A', r, hr, e', he'⟩ := hC
  let σ := e'.symm.toLinearMap.comp (α.comp e.toLinearMap)
  have hσ : ∀ x y, (C.compl₁₂ e'.toLinearMap e'.toLinearMap) (σ x) (σ y) =
      (B.compl₁₂ e.toLinearMap e.toLinearMap) x y := by
    intro x y
    change C (e' (e'.symm (α (e x)))) (e' (e'.symm (α (e y)))) = B (e x) (e y)
    rw [e'.apply_symm_apply, e'.apply_symm_apply, hα]
  exact (geometricTateSpecialization.{u,u} k K ℓ hk hK G H d hd hc hd' hc' A q A' r hq hr
    _ _ he he' σ hσ).1 δ ε hδ hε

/-- The specialization map goes from the special fibre to the general fibre. -/
private theorem compare_on_chart {ℓ : ℕ} [Fact ℓ.Prime] {T : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace T] {H : CommGroupScheme T} {d : ℕ}
    (hd : SmoothOfRelativeDimension d H.X.hom) (hc : GeometricallyConnected H.X.hom)
    (h : HasPolarizedTateFibers ℓ H) {s t : T} (hst : s ⤳ t) {δ ε : ℕ}
    (hs : HasAffineDimension ((CommGroupScheme.baseChange (geometricPoint T s)).obj H) δ)
    (ht : HasAffineDimension ((CommGroupScheme.baseChange (geometricPoint T t)).obj H) ε) :
    δ ≤ ε := by
  have hsmooth (x : T) : SmoothOfRelativeDimension d
      ((CommGroupScheme.baseChange (geometricPoint T x)).obj H).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd H.X.hom (geometricPoint T x)))
  have hconn (x : T) : ConnectedSpace
      ((CommGroupScheme.baseChange (geometricPoint T x)).obj H).X.left :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := H.X.hom))
      _ (geometricPoint T x)
  obtain ⟨M, b, hb, hfib⟩ := h
  obtain ⟨hℓs, B, hB, hBs⟩ := hfib s
  obtain ⟨hℓt, C, hC, hCt⟩ := hfib t
  obtain ⟨f, α, hα⟩ := (condensedQbarSpecialization ℓ T).2.2 s t hst
  have heq := (condensedQbarPairing ℓ T M b hb).2.2 s t f α hα B C hB hC
  exact compare_realizations hℓt hℓs (hsmooth t) (hconn t) (hsmooth s) (hconn s)
    hCt hBs (α.app M).hom heq ht hs

/-- Compute both affine dimensions on the same relative component. -/
private theorem compare_on_component {ℓ : ℕ} [Fact ℓ.Prime] {T : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace T] {P H : CommGroupScheme T} {d : ℕ}
    (hd : SmoothOfRelativeDimension d P.X.hom) (i : H ⟶ P)
    (hi : IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i))
    (h : HasPolarizedTateFibers ℓ H) : AffineDimensionSpecializes P := by
  obtain ⟨J, j, hj, _, hc⟩ := RelativeIdentityComponent.smoothExistence T P.toGrp
    (SmoothOfRelativeDimension.smooth d P.X.hom)
  have hconn : GeometricallyConnected H.X.hom := hi.geometricallyConnected hj
  let u := (CommGroupScheme.groupHom i).hom.hom
  have : IsOpenImmersion u.left := hi.isOpenImmersion
  have hsmooth : SmoothOfRelativeDimension d H.X.hom := by
    rw [← Over.w u]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d) (u.left ≫ P.X.hom))
  have hiff := (affineDimensionAt T P d hd).2.2.1 H i hi
  intro s t hst δ ε hs ht
  exact compare_on_chart hsmooth hconn h hst ((hiff s δ).mp hs) ((hiff t ε).mp ht)

/-- Lift a generalization to the étale neighbourhood of the special point. -/
theorem affineDimensionSpecializes_of_local_polarizations {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Scheme.{u}} {P : CommGroupScheme S} {d : ℕ} (hd : SmoothOfRelativeDimension d P.X.hom)
    (h : HasEtaleLocalPolarizedTateFibers ℓ P) : AffineDimensionSpecializes P := by
  intro s t hst δ ε hs ht
  obtain ⟨T, p, t', hp, rfl, hT, H, i, hi, hpol⟩ := h t
  obtain ⟨s', hst', rfl⟩ := Flat.generalizingMap p hst
  have hd' : SmoothOfRelativeDimension d ((CommGroupScheme.baseChange p).obj P).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd P.X.hom p))
  have hiff := (affineDimensionAt S P d hd).2.2.2 T p
  exact compare_on_component hd' i hi hpol s' t' hst' δ ε
    ((hiff s' δ).mpr hs) ((hiff t' ε).mpr ht)

/-- Specialization, the generic minimum and the codimension criterion. -/
theorem affineDimensionSpecialization : AffineDimensionSpecializationStatement.{u} := by
  intro ℓ _ S P d hd h
  have hspec := affineDimensionSpecializes_of_local_polarizations hd h
  exact ⟨hspec, (deltaRegularity S P d hd).2.2.2.2.2 hspec⟩

end Langlands.Ngo.Support
