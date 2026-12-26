import Langlands.Stabilization.Local.PadicGlobalization
import Langlands.Stabilization.Local.PadicSplittingProof
import Langlands.Stabilization.Local.NormPowerExtensionProof
import Langlands.Weil.Local.FiniteGaloisTower
import Langlands.ClassFieldTheory.Local.WeilReciprocityProof
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

noncomputable section

namespace Langlands.Stabilization.Local.PadicGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local
open LocalClassField LocalFactor.RankOne

universe u

private theorem factor {W G H : Type*} [Group W] [Group G] [Group H] (q : W →* G) (r : W →* H)
    (hq : Function.Surjective q) (hr : Function.Surjective r) (hle : q.ker ≤ r.ker) :
    ∃ π : G →* H, Function.Surjective π ∧ π.comp q = r := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let π := (QuotientGroup.lift q.ker r hle).comp e.symm.toMonoidHom
  have hp (x : W) : π (q x) = r x := by
    change QuotientGroup.lift q.ker r hle (e.symm (e (QuotientGroup.mk x))) = r x
    rw [MulEquiv.symm_apply_apply]
    rfl
  refine ⟨π, ?_, MonoidHom.ext hp⟩
  intro a
  obtain ⟨x, rfl⟩ := hr a
  exact ⟨q x, hp x⟩

private def reindex {W G H : Type*} [Group W] [TopologicalSpace W] [Group G] [Group H]
    {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    {σ : H →* D.datum.Aut} {hσ : ∀ g, Commute (σ g) θ.val}
    {q : W →* G} {r : W →* H} (π : G →* H) (hp : π.comp q = r)
    (x : Cocycle (terms D θ σ hσ) r) :
    Cocycle (terms D θ (σ.comp π) (fun a => hσ (π a))) q where
  f := x.f
  continuous := x.continuous
  b := x.b
  law a b := by
    change x.f (a * b) = x.f a * (terms D θ σ hσ).first (π.comp q a) (x.f b)
    rw [hp, x.law]
  compat a := by
    change (terms D θ σ hσ).second (π.comp q a) x.b = x.b * (terms D θ σ hσ).d (x.f a)
    rw [hp, x.compat]

private theorem direct {p : ℕ} [Fact p.Prime] (F K L : PadicField.{u} p)
    (f : F.Carrier →ₐ[Padic p] K.Carrier) (g : K.Carrier →ₐ[Padic p] L.Carrier)
    (hK : letI := extensionAlgebra F K f; IsGalois F.Carrier K.Carrier)
    (e : ReciprocityCandidate K) (he : GeometricWeilReciprocityRelation K K.canonicalTopologicalData e)
    {A : Type*} [CommGroup A] (u₀ : localWeilGroup F → A) (χ : K.Carrierˣ → A)
    (hk : ∀ y, u₀ (extensionWeilMap F K f y) = χ (reciprocityUnits K e y)⁻¹)
    (y : localWeilGroup L) (a : A) (ha : u₀ (extensionWeilMap F K f (extensionWeilMap K L g y)) = a)
    (hfix : letI := extensionAlgebra F K f
            ∀ (s : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b,
              χ (Units.mapEquiv s.toRingEquiv.toMulEquiv b) = a → χ b = a) :
    letI := extensionAlgebra F K f
    extensionWeilMap F L (g.comp f) y ∈ (finiteGaloisQuotient F K f hK).toMonoidHom.ker ∧
      u₀ (extensionWeilMap F L (g.comp f) y) = a := by
  let := extensionAlgebra F K f
  let κ := FiniteGaloisTower.towerCorrection F K L f g
  let τ := finiteGaloisAbsoluteConjugation F K f hK κ
  let w := τ.symm (extensionWeilMap K L g y)
  have hw : τ w = extensionWeilMap K L g y := τ.apply_symm_apply _
  have hdir : extensionWeilMap F L (g.comp f) y = extensionWeilMap F K f w := by
    apply (galoisConjugationWeil F κ).injective
    rw [← extensionWeilMap_finiteGaloisAbsoluteConjugation F K f hK, hw]
    exact (FiniteGaloisTower.extensionWeilMap_comp F K L f g y).symm
  rw [hdir, hk]
  refine ⟨(finiteGaloisQuotientKernelEquiv F K f hK w).property, ?_⟩
  rw [← hw, hk, reciprocityUnits_finiteGaloisAbsoluteConjugation F K f hK e he,
    ← map_inv] at ha
  exact hfix (finiteGaloisRestriction F K f hK κ) _ ha

private theorem completion_character {E : Type u} [Field E] [NumberField E] (v : FinitePlace E)
    {p : ℕ} [Fact p.Prime] (h : residuePrime v = p) :
    ∀ η : (FiniteCompletion E v)ˣ →* ℂˣ,
      (letI := (padicFieldAt v h).canonicalTopologicalData.topology
       Continuous η) →
      (∀ b ∈ (padicFieldAt v h).canonicalTopologicalData.unitSubgroup, η b = 1) →
      ∃ ψ : (FiniteCompletion E v)ˣ →ₜ* ℂˣ,
        (∀ b ∈ (Submonoid.ofClass (v.adicCompletionIntegers E)).units, ψ b = 1) ∧
        ∀ b, ψ b = η b := by
  subst h
  intro η hc hu
  have ht := congrArg (fun t : TopologicalSpace (v.adicCompletion E) =>
    letI := t
    Continuous η) (completion_topology_eq v)
  have hc' : Continuous η := Eq.mpr ht hc
  refine ⟨⟨η, hc'⟩, ?_, fun b => rfl⟩
  intro b hb
  apply hu
  apply (mem_unitSubgroup_iff_of_vle (topologicalData v) Valued.v (topologicalData_vle v) b).mpr
  exact (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := E) (v := v) (a := b)).mp hb

set_option maxHeartbeats 1600000 in
theorem globalize : Statement.{u} := by
  intro F _ _ p K
  let := (padicField p).algebra
  intro f
  let := extensionAlgebra (padicField p) K f
  let := K.canonicalTopologicalData.topology
  intro hK D θ σ hσ x
  obtain ⟨e, he, _⟩ := weilReciprocityTheorems.1 _ K K.canonicalTopologicalData
  obtain ⟨χ, φ, E₀, hk, hact, _, hφ, hd, hE, ha, hg, hall⟩ :=
    PadicSplitting.split.{u,u} (padicField p) K f hK e he σ hσ (Quotient.mk _ x)
  have hχ (w) : x.f (extensionWeilMap (padicField p) K f w) = χ (reciprocityUnits K e w)⁻¹ := by
    have h := hk (finiteGaloisQuotientKernelEquiv (padicField p) K f hK w)
    rw [finiteGaloisKernelReciprocity_apply] at h
    exact h
  refine ⟨E₀, φ, hE, ha, hg, hφ, hd, ?_⟩
  intro c Ω _ _ _ h S E v unique
  let L := towerPadicField p v.val
  let := L.algebra
  intro g hgf hE₀ j hj
  obtain ⟨v', eL, r, hr⟩ := hj E
  have hv : v' = v := unique.elim _ _
  subst v'
  obtain ⟨η, hu, hη⟩ := hall L g hE₀ eL hr.1
  obtain ⟨ψ, hψ, hψη⟩ := (by
    let := L.canonicalTopologicalData.topology
    exact completion_character v.val (residuePrime_eq p v.val) η.toMonoidHom η.continuous hu :
    ∃ ψ : (FiniteCompletion E v.val)ˣ →ₜ* ℂˣ,
      (∀ b ∈ (Submonoid.ofClass (v.val.adicCompletionIntegers E)).units, ψ b = 1) ∧
      ∀ b, ψ b = η b)
  let q := (projection S E).comp j.toMonoidHom
  let qK := (finiteGaloisQuotient (padicField p) K f hK).toMonoidHom
  have hdir (w : localWeilGroup L) :
      RelativeWeilGroup.completionWeilMap p v.val w ∈ qK.ker ∧
      x.f (RelativeWeilGroup.completionWeilMap p v.val w) =
        φ (ψ (reciprocityUnits L eL w)⁻¹) := by
    rw [hψη]
    have hh := direct (padicField p) K L f g hK e he x.f χ hχ w
      (φ (η (reciprocityUnits L eL w)⁻¹)) (hη w) (by
        intro s b hb
        rw [hact] at hb
        exact ((terms D θ σ hσ).first s).injective (hb.trans (hφ s _).symm))
    rw [hgf] at hh
    exact hh
  have hle : q.ker ≤ qK.ker := by
    intro k hk'
    have hm : k ∈ (RelativeWeilGroup.completionWeilMap p v.val).toMonoidHom.range := by
      rw [← RelativeWeilGroup.ker_projection_comp_eq hr, MonoidHom.mem_ker]
      have hh : RelativeWeilGroup.projection c F E (S.toLevel E (j k)) = 1 := hk'
      change RelativeWeilGroup.projection c F E (S.conjLevelMap E r j k) = 1
      rw [WeilMapSystem.conjLevelMap_apply, map_mul, map_mul, hh, map_inv, mul_one, mul_inv_cancel]
    obtain ⟨w, rfl⟩ := hm
    exact (hdir w).1
  obtain ⟨π, hπ, hp⟩ := factor q qK (projection_onto S E p unique j hj)
    (finiteGaloisQuotient_surjective (padicField p) K f hK) hle
  let y := reindex π hp x
  refine ⟨π, hπ, hp, y, rfl, rfl, ?_⟩
  let P := terms D θ (σ.comp π) (fun a => hσ (π a))
  let ev : (Unit → ℂˣ) →ₜ* ℂˣ :=
    { toFun := fun t => t ()
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_apply _ }
  obtain ⟨s, _, hz⟩ := (NormPowerExtension.globalize S E p unique j hj v eL r hr P
    (Quotient.mk _ y) (φ.comp ev) (fun a b => hφ (π a) (ev b)) (fun b => hd (ev b))).mp
    ⟨fun _ => ψ, fun _ => hψ, by
      intro w k hw
      change x.f k.val = φ (ψ (reciprocityUnits L eL w)⁻¹)
      rw [← hw]
      exact (hdir w).2⟩
  exact ⟨s (), hz⟩

end Langlands.Stabilization.Local.PadicGlobalization
