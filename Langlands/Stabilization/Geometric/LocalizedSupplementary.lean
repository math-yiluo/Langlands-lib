import Langlands.Endoscopy.Global.Principal
import Langlands.Endoscopy.Global.EllipticData
import Langlands.Endoscopy.Global.AuxiliaryCharacter
import Langlands.Stabilization.Ordinary.WeilPullback
import Langlands.Stabilization.Geometric.LocalArthurIndividual

/-! # Localization of the nonprincipal supplementary distribution -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Data Endoscopy.Parameter Local.Weighted
open Langlands.Global Langlands.Global.CompletionPadic Endoscopy.Global
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [NumberField F] {G : Setting F}
  {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CharZero k] {X M : SourceSpace k}

namespace LocalizedLevi

/-- A central parameter already gives the whole dual group, by
connectedness of the original dual. -/
theorem principal_iff {d : G.Datum} : d.IsPrincipal ↔ d.datum.s ∈ Data.center G.L := by
  refine ⟨Setting.Datum.IsPrincipal.s_mem_center, fun hs => ?_⟩
  apply Setting.Datum.isPrincipal_iff_dual.mpr
  apply SetLike.coe_injective
  change {g | MonoidHom.inl (ComplexGL G.L.untwisted.n) G.W g ∈ d.datum.group} =
    {g | MonoidHom.inl (ComplexGL G.L.untwisted.n) G.W g ∈ G.L.untwisted.group}
  rw [d.datum.dual_eq]
  have he : {g | g ∈ G.L.untwisted.dual ∧ d.datum.s * g = g * d.datum.s} =
      {g | MonoidHom.inl (ComplexGL G.L.untwisted.n) G.W g ∈ G.L.untwisted.group} := by
    ext g
    exact ⟨fun h => h.1, fun h => ⟨h, (Subgroup.mem_centralizer_iff.mp hs.2 g h).symm⟩⟩
  rw [he]
  exact IsPreconnected.connectedComponentIn G.L.untwisted.connected.isPreconnected
    G.L.untwisted.group.one_mem

theorem noncentral_of_equivalent {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D E : EndoscopicDatum L a}
    (he : D.Equivalent E) (hd : D.s ∉ center L.toMatrixLGroup) :
    E.s ∉ center L.toMatrixLGroup := by
  obtain ⟨x, hx, -, z, hz, heq⟩ := he
  intro hE
  have hc := (center L.toMatrixLGroup).mul_mem hz hE
  have hcomm := Subgroup.mem_centralizer_iff.mp hc.2 x hx
  have hs : D.s = z * E.s := by
    apply mul_left_cancel (a := x)
    simpa [mul_assoc, hcomm] using congrArg (· * x) heq
  exact hd (hs.symm ▸ hc)

/-- For the completion in its canonical local field model, the arithmetic
Weil realization supplies an identification over the absolute Galois group. -/
theorem exists_identify (A : G.WeilModel) (v : FinitePlace F) :
    letI := (padicField v).canonicalTopologicalData.topology
    letI := (padicField v).canonicalTopologicalData.valuativeRel
    letI := (padicField v).canonicalTopologicalData.localField
    letI := (padicField v).algebra
    letI := Algebra.charZero_of_charZero (Padic (residuePrime v)) (padicField v).Carrier
    ∃ p : WeilAt (padicField v).Carrier ≃ₜ* G.Wv (.inr v), ∀ w,
      G.localProjection (.inr v) (p w) =
        Weil.Local.SepClosed.localProjection (padicField v).Carrier
          (AlgebraicClosure (padicField v).Carrier) w := by
  obtain ⟨p, hp, -⟩ := A.finite v
  exact ⟨p, hp⟩

variable (d : G.Datum) (v : FinitePlace F) (p : WeilAt k ≃ₜ* G.Wv (.inr v))

/-- Restrict along the specified local Weil map and express the result
in the Weil coordinates of the local test spaces. -/
abbrev restriction :=
  (d.localize (.inr v)).weilPullback (ContinuousMonoidHom.toContinuousMonoidHom p)

theorem restriction_elliptic :
    (restriction d v p).IsElliptic ↔ (d.localize (.inr v)).IsElliptic :=
  (d.localize (.inr v)).isElliptic_weilPullback_iff p.surjective.denseRange

theorem restriction_noncentral (hd : ¬ d.IsPrincipal) :
    (restriction d v p).s ∉ center
      (((G.L.weilPullback (G.localization (.inr v)).toMonoidHom).weilPullback
        (ContinuousMonoidHom.toContinuousMonoidHom p).toMonoidHom)) := by
  have h := ArthurIndividualData.nonprincipal_localize d (.inr v)
    (mt principal_iff.mpr hd)
  have he := congrArg (fun H : Subgroup (ComplexGL G.L.n) => d.datum.s ∈ H)
    (center_weilPullback (G.L.weilPullback (G.localization (.inr v)).toMonoidHom)
      (ContinuousMonoidHom.toContinuousMonoidHom p).toMonoidHom)
  exact fun hs => h (he.mp hs)

def weighted {D : TwistedMatrixLGroup (WeilAt k)} {a : WeilAt k → ComplexGL D.n}
    {E : EndoscopicDatum D a} (T : MatchedTarget M E) : LocalWeightedDatum M (WeilAt k) where
  dual := D
  cocycle := a
  datum := E
  Y := T.Y
  pair := T.pair
  transfer := T.transfer
  matchesTests := T.matchesTests

end LocalizedLevi

/-- The local Levi transfer uses a representative equivalent to the
restriction of the specified global datum at the given finite place. -/
structure LocalizedLevi (d : G.Datum) (v : FinitePlace F)
    (e : LocalWeightedDatum M (WeilAt k)) where
  identify : WeilAt k ≃ₜ* G.Wv (.inr v)
  datum : StandardEndoscopicDatum
    ((G.L.weilPullback (G.localization (.inr v)).toMonoidHom).weilPullback
      (ContinuousMonoidHom.toContinuousMonoidHom identify).toMonoidHom)
  equivalent : (LocalizedLevi.restriction d v identify).Equivalent datum
  target : MatchedTarget M datum
  realizes : e = LocalizedLevi.weighted target

namespace LocalizedLevi

variable {d : G.Datum} {v : FinitePlace F} {e : LocalWeightedDatum M (WeilAt k)}
  (P : LocalizedLevi d v e)

def canonical (d : G.Datum) (v : FinitePlace F) (p : WeilAt k ≃ₜ* G.Wv (.inr v))
    (T : MatchedTarget M (restriction d v p)) :
    LocalizedLevi d v (weighted T) where
  identify := p
  datum := restriction d v p
  equivalent := ⟨1, (restriction d v p).aut.one_mem⟩
  target := T
  realizes := rfl

include P

theorem untwisted : e.dual.twist = 1 := by rw [P.realizes]; rfl

theorem noncentral (hd : ¬ d.IsPrincipal) : e.datum.s ∉ center e.dual.toMatrixLGroup := by
  rw [P.realizes]
  exact noncentral_of_equivalent P.equivalent (restriction_noncentral d v P.identify hd)

theorem elliptic_iff : e.datum.IsElliptic ↔ (d.localize (.inr v)).IsElliptic := by
  obtain ⟨x, hx⟩ := P.equivalent
  have he := ((endoscopicConjugacyLaws _ _ _ (restriction d v P.identify) x).2 _ hx).1
  rw [P.realizes]
  exact he.symm.trans (restriction_elliptic d v P.identify)

omit P

variable {t : LocalTriplet X} {L : SourceLevi X M}

theorem elliptic (C : ComparisonInputs t L) (i : C.E.Idx)
    (P : LocalizedLevi d v (C.E.levi i)) : (d.localize (.inr v)).IsElliptic :=
  P.elliptic_iff.mp (C.E.ambient i).elliptic

/-- Apply the proper-sum comparison at the localization of a specified
nonprincipal global datum. No comparison for the current group is used. -/
theorem supplementary_eq (C : ComparisonInputs t L) (i : C.E.Idx)
    (P : LocalizedLevi d v (C.E.levi i)) (hd : ¬ d.IsPrincipal)
    (D : ArthurIndividualData (C.E.ambient i) t.dimSC)
    (hm : D.Matched (C.stable i))
    {IE S : stableGeom (C.E.levi i).Y →ₗ[ℂ] Dist X.tests}
    (he : D.Equations C.invariant.integral IE S) (δ : stableGeom (C.E.levi i).Y) :
    S δ = individualDifference C i δ.val :=
  D.supplementary_eq C i P.untwisted (P.noncentral hd) hm he δ

/-- With the same choices of auxiliary groups and lower stable rows, the
equations hold directly for the individual difference. -/
theorem common_equations (C : ComparisonInputs t L) (i : C.E.Idx)
    (P : LocalizedLevi d v (C.E.levi i)) (hd : ¬ d.IsPrincipal)
    (small : ∀ j, SmallerTarget ((C.E.ambient i).E.target j).Y t.dimSC) :
    (ArthurIndividualData.common _ (C.stable i) P.untwisted (P.noncentral hd) small).Equations
      C.invariant.integral
      ((C.invariant.integral.comp (C.E.levi i).transfer.dualMap).comp
        (stableGeom (C.E.levi i).Y).subtype)
      ((individualDifference C i).comp (stableGeom (C.E.levi i).Y).subtype) :=
  ArthurIndividualData.equations_individual C i _ P.untwisted (P.noncentral hd)
    (ArthurIndividualData.common_matched _ _ _ _)

end LocalizedLevi
end Langlands.Stabilization.Geometric
