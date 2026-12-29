import Langlands.Stabilization.Local.FinitePlaceGlobalization
import Langlands.Stabilization.Local.FieldTowerProof
import Langlands.Stabilization.Local.PadicSplittingProof
import Langlands.Stabilization.Local.NormPowerExtensionProof
import Langlands.Stabilization.Local.LeviComparisonProof
import Langlands.Stabilization.Local.CentralImageProof
import Langlands.Weil.Local.FiniteGaloisTower
import Langlands.Weil.Local.ExtensionWeilEquiv
import Langlands.ClassFieldTheory.Local.WeilReciprocityProof
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

noncomputable section

namespace Langlands.Stabilization.Local.FinitePlaceGlobalization

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW TwistedTerms
open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization Weil.Local LeviComparison
open LocalClassField LocalFactor.RankOne
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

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

private theorem completion_character {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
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


section Central

variable {Γ W L : Type} [Group Γ] [Group W] [TopologicalSpace W] [Group L] [TopologicalSpace L]
  {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ}

private theorem correct [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hq : Continuous q) (j : L →ₜ* W)
    (a : centralCocycles D (CentralImage.action D σ q))
    (b : centralCocycles D (CentralImage.action D σ (q.comp j.toMonoidHom)))
    (he : centralClass D _ b = centralClass D _ (CentralImage.pull j a)) :
    ∃ a' : centralCocycles D (CentralImage.action D σ q),
      centralClass D _ a' = centralClass D _ a ∧ ∀ w, a'.val (j w) = b.val w := by
  obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp he
  let s := CentralImage.action D σ q
  let d : centralCocycles D s := ⟨coboundary D s t, by
    constructor
    · intro y
      exact (continuous_of_discreteTopology (f := fun g : Γ =>
        (t * centreAction D (σ g) t⁻¹).val y)).comp hq
    · intro g k
      change t * s (g * k) t⁻¹ = t * s g t⁻¹ * s g (t * s k t⁻¹)
      rw [map_mul s, MulAut.mul_apply, map_mul (s g), map_inv (s g) t]
      simp only [mul_assoc, inv_mul_cancel_left]⟩
  refine ⟨d * a, ?_, fun w => ?_⟩
  · apply QuotientGroup.eq_iff_div_mem.mpr
    rw [mul_div_cancel_right]
    exact ⟨t, rfl⟩
  · have e : d.val (j w) = b.val w / a.val (j w) := congrFun ht w
    exact (congrArg (· * a.val (j w)) e).trans (div_mul_cancel _ _)

private theorem central_lift [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hσ : ∀ g, Commute (σ g) θ.val) (hq : Continuous q) (j : L →ₜ* W)
    (z : H10 (terms D θ σ hσ) q)
    (b : centralCocycles D (CentralImage.action D σ (q.comp j.toMonoidHom)))
    (hb : CentralImage.Image hσ (localize j z) (centralClass D _ b)) :
    ∃ a : centralCocycles D (CentralImage.action D σ q),
      CentralImage.Image hσ z (centralClass D _ a) ∧ ∀ w, a.val (j w) = b.val w := by
  obtain ⟨c, him, -⟩ := (CentralImage.centralize hσ q hq z).1
  obtain ⟨x, t, a, hx, ht, rfl, ha⟩ := him
  have hi : CentralImage.Image hσ z (centralClass D _ a) := ⟨x, t, a, hx, ht, rfl, ha⟩
  have hp := (CentralImage.centralize hσ q hq z).2 a hi j
  have hu := (CentralImage.centralize hσ (q.comp j.toMonoidHom)
    (hq.comp j.continuous) (localize j z)).1
  obtain ⟨a', he, h⟩ := correct hq j a b (hu.unique hb hp)
  exact ⟨a', he.symm ▸ hi, h⟩

private theorem reindex_image {H : Type} [Group H] {τ : H →* D.datum.Aut}
    {r : L →* H} {p : L →* Γ} (π : Γ →* H) (hp : π.comp p = r)
    (hτ : ∀ g, Commute (τ g) θ.val)
    (x : Cocycle (terms D θ τ hτ) r)
    (a₀ : centralCocycles D (CentralImage.action D τ r))
    (hi : CentralImage.Image hτ (Quotient.mk _ x) (centralClass D _ a₀))
    (y : Cocycle (terms D θ (τ.comp π) (fun g => hτ (π g))) p)
    (hf : y.f = x.f) (hb : y.b = x.b) :
    ∃ b : centralCocycles D (CentralImage.action D (τ.comp π) p),
      CentralImage.Image (fun g => hτ (π g)) (Quotient.mk _ y) (centralClass D _ b) ∧
      b.val = a₀.val := by
  subst r
  obtain ⟨z, t, a, hz, ht, ha, hc⟩ := hi
  let z' : Cocycle (terms D θ (τ.comp π) (fun g => hτ (π g))) p :=
    ⟨z.f, z.continuous, z.law, z.b, z.compat⟩
  refine ⟨a₀, ⟨z', t, a, Quotient.sound ?_, ht, ha, hc⟩, rfl⟩
  obtain ⟨v, hv, hw⟩ : Equivalent z x := Quotient.exact hz
  exact ⟨v, hb.trans hv, fun g => (congrFun hf g).trans (hw g)⟩

end Central

private theorem cancel_conjugation {ℓ : ℕ} [Fact ℓ.Prime] (P : PadicField.{0} ℓ)
    (α β : Field.absoluteGaloisGroup P.Carrier) (w : localWeilGroup P) :
    galoisConjugationWeil P (α * β⁻¹) (galoisConjugationWeil P β w) =
      galoisConjugationWeil P α w := by
  apply Subtype.ext
  apply Prod.ext
  · change (α * β⁻¹) * (β * localProjection P w * β⁻¹) * (α * β⁻¹)⁻¹ =
      α * localProjection P w * α⁻¹
    group
  · rfl

private theorem transport {B N : Type} [Field B] [NumberField B] [Field N] [NumberField N]
    [Algebra B N] (t : FinitePlace B) (v : FinitePlacesAbove N t)
    {ℓ : ℕ} [Fact ℓ.Prime] (ht : residuePrime t = ℓ)
    (P K : PadicField.{0} ℓ) (f : P.Carrier →ₐ[Padic ℓ] K.Carrier) :
    let T := padicFieldAt t ht
    let L := padicFieldAt v.val ((residuePrime_eq t v.val).trans ht)
    letI := T.algebra
    letI := L.algebra
    ∀ (b : P.Carrier ≃ₐ[Padic ℓ] T.Carrier) (g : K.Carrier →ₐ[Padic ℓ] L.Carrier),
      (∀ x, g (f x) = algebraMap (FiniteCompletion B t) (FiniteCompletion N v.val) (b x)) →
      ∀ (hK : letI := extensionAlgebra P K f; IsGalois P.Carrier K.Carrier)
        {A : Type} [CommGroup A] [TopologicalSpace A]
        (x : localWeilGroup P → A) (φ : ℂˣ →ₜ* A),
      (∀ e : ReciprocityCandidate L,
        GeometricWeilReciprocityRelation L L.canonicalTopologicalData e →
        letI := L.canonicalTopologicalData.topology
        ∃ η : L.Carrierˣ →ₜ* ℂˣ,
          (∀ a ∈ L.canonicalTopologicalData.unitSubgroup, η a = 1) ∧
          ∀ w, x (extensionWeilMap P K f (extensionWeilMap K L g w)) =
            φ (η (reciprocityUnits L e w)⁻¹)) →
      letI := extensionAlgebra P K f
      ∃ (u : localWeilGroup (padicField t) ≃ₜ* localWeilGroup P)
        (κ : Field.absoluteGaloisGroup P.Carrier),
        (∀ w, u w = galoisConjugationWeil P κ
          (extensionWeilMap P T b.toAlgHom ((padicFieldAtWeilEquiv t ht).symm w))) ∧
        (∀ w, u (RelativeWeilGroup.completionWeilMap t v.val w) ∈
          (finiteGaloisQuotient P K f hK).toMonoidHom.ker) ∧
        ∀ e : ReciprocityCandidate (towerPadicField t v.val),
          GeometricWeilReciprocityRelation _ (towerPadicField t v.val).canonicalTopologicalData e →
          ∃ ψ : (FiniteCompletion N v.val)ˣ →ₜ* ℂˣ,
            (∀ a ∈ (Submonoid.ofClass (v.val.adicCompletionIntegers N)).units, ψ a = 1) ∧
            ∀ w, x (u (RelativeWeilGroup.completionWeilMap t v.val w)) =
              φ (ψ (reciprocityUnits (towerPadicField t v.val) e w)⁻¹) := by
  subst ℓ
  intro T L
  let := T.algebra
  let := L.algebra
  intro b g hgf hK A _ _ x φ hall
  let := extensionAlgebra P K f
  let d := RelativeWeilGroup.completionPadicAlgHom t v.val
  let α := FiniteGaloisTower.towerCorrection P K L f g
  let β := FiniteGaloisTower.towerCorrection P T L b.toAlgHom d
  let u := (extensionWeilEquiv P T b).trans (galoisConjugationWeil P (α * β⁻¹))
  have heq (w : localWeilGroup L) :
      u (RelativeWeilGroup.completionWeilMap t v.val w) =
        extensionWeilMap P K f (extensionWeilMap K L g w) := by
    change galoisConjugationWeil P (α * β⁻¹)
      (extensionWeilMap P T b.toAlgHom (extensionWeilMap T L d w)) = _
    have he : g.comp f = d.comp b.toAlgHom := AlgHom.ext hgf
    refine (congrArg (galoisConjugationWeil P (α * β⁻¹))
      (FiniteGaloisTower.extensionWeilMap_comp P T L b.toAlgHom d w)).trans ?_
    refine (cancel_conjugation P α β _).trans ?_
    refine Eq.trans ?_ (FiniteGaloisTower.extensionWeilMap_comp P K L f g w).symm
    exact congrArg (fun a => galoisConjugationWeil P α (extensionWeilMap P L a w)) he.symm
  refine ⟨u, α * β⁻¹, fun _ => rfl, ?_, ?_⟩
  · intro w
    exact (congrArg (finiteGaloisQuotient P K f hK) (heq w)).trans
      (finiteGaloisQuotientKernelEquiv P K f hK (extensionWeilMap K L g w)).property
  · intro e he
    obtain ⟨η, hu, hη⟩ := hall e he
    obtain ⟨ψ, hψ, hψη⟩ := (by
      let := L.canonicalTopologicalData.topology
      exact completion_character v.val (residuePrime_eq t v.val) η.toMonoidHom η.continuous hu :
      ∃ ψ : (FiniteCompletion N v.val)ˣ →ₜ* ℂˣ,
        (∀ a ∈ (Submonoid.ofClass (v.val.adicCompletionIntegers N)).units, ψ a = 1) ∧
        ∀ a, ψ a = η a)
    refine ⟨ψ, hψ, fun w => ?_⟩
    exact (congrArg x (heq w)).trans ((hη w).trans (congrArg φ (hψη _).symm))

attribute [local instance] FiniteGaloisLayer.galoisTopology

set_option maxHeartbeats 1200000 in
private theorem extend_pair {B Ω : Type} [Field B] [NumberField B] [Field Ω]
    [Algebra B Ω] [IsAlgClosure B Ω] (N : FiniteGaloisIntermediateField B Ω)
    (t : FinitePlace B) (v : FinitePlacesAbove N t) (hu : Subsingleton (FinitePlacesAbove N t))
    {Γ : Type} [Group Γ] {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    {σ : Γ →* D.datum.Aut} (hσ : ∀ g, Commute (σ g) θ.val)
    (r : localWeilGroup (padicField t) →* Γ) (hr : Function.Surjective r)
    (x : Cocycle (terms D θ σ hσ) r)
    (a₀ : centralCocycles D (CentralImage.action D σ r))
    (hi : CentralImage.Image hσ (Quotient.mk _ x) (centralClass D _ a₀))
    (φ : ℂˣ →ₜ* First D θ)
    (hφ : ∀ g d, (terms D θ σ hσ).first g (φ d) = φ d)
    (hd : ∀ d, (terms D θ σ hσ).d (φ d) = 1)
    (hker : ∀ w, RelativeWeilGroup.completionWeilMap t v.val w ∈ r.ker)
    (hall : ∀ e : ReciprocityCandidate (towerPadicField t v.val),
      GeometricWeilReciprocityRelation _ (towerPadicField t v.val).canonicalTopologicalData e →
      ∃ ψ : (FiniteCompletion N v.val)ˣ →ₜ* ℂˣ,
        (∀ a ∈ (Submonoid.ofClass (v.val.adicCompletionIntegers N)).units, ψ a = 1) ∧
        ∀ w, x.f (RelativeWeilGroup.completionWeilMap t v.val w) =
          φ (ψ (reciprocityUnits (towerPadicField t v.val) e w)⁻¹))
    {c : FundamentalClass.ClassFamily.{0}} {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c B Ω h) (j : localWeilGroup (padicField t) →ₜ* S.WeilGroup)
    (hj : S.IsLocalWeilMap t j) :
    ∃ π : (N ≃ₐ[B] N) →* Γ, Function.Surjective π ∧ π.comp ((projection S N).comp j.toMonoidHom) = r ∧
      let hπ := fun g => hσ (π g)
      let q := projection S N
      ∃ (z : H10 (terms D θ (σ.comp π) hπ) q) (s : ℂ)
        (y : Cocycle (terms D θ (σ.comp π) hπ) (q.comp j.toMonoidHom))
        (a : centralCocycles D (CentralImage.action D (σ.comp π) q)),
        localize j z = Quotient.mk _ y ∧ y.f = x.f ∧ y.b = x.b ∧
        CentralImage.Image hπ z (centralClass D _ a) ∧
        (∀ w, a.val (j w) = a₀.val w) ∧
        character z = (φ.comp (HeckeCharacter.normPower N s)).comp (toClasses S N) := by
  obtain ⟨v', e, m, hm⟩ := hj N
  have hv : v' = v := hu.elim _ _
  subst v'
  obtain ⟨ψ, hψ, hχ⟩ := hall e hm.1
  let q := (projection S N).comp j.toMonoidHom
  have hle : q.ker ≤ r.ker := by
    intro k hk
    have hw : k ∈ (RelativeWeilGroup.completionWeilMap t v.val).toMonoidHom.range := by
      rw [← RelativeWeilGroup.ker_projection_comp_eq hm, MonoidHom.mem_ker]
      have hh : RelativeWeilGroup.projection c B N (S.toLevel N (j k)) = 1 := hk
      change RelativeWeilGroup.projection c B N (S.conjLevelMap N m j k) = 1
      rw [WeilMapSystem.conjLevelMap_apply, map_mul, map_mul, hh, map_inv, mul_one, mul_inv_cancel]
    obtain ⟨w, rfl⟩ := hw
    exact hker w
  obtain ⟨π, hπ, hp⟩ := factor q r (projection_onto S N t hu j hj) hr hle
  let y := reindex π hp x
  let P := terms D θ (σ.comp π) (fun a => hσ (π a))
  let ev : (Unit → ℂˣ) →ₜ* ℂˣ :=
    { toFun := fun d => d ()
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_apply _ }
  obtain ⟨s, _, z, ⟨hz, hc⟩, -⟩ := (NormPowerExtension.globalize S N t hu j hj v e m hm P
    (Quotient.mk _ y) (φ.comp ev) (fun a b => hφ (π a) (ev b)) (fun b => hd (ev b))).mp
    ⟨fun _ => ψ, fun _ => hψ, by
      intro w k hw
      change x.f k.val = φ (ψ (reciprocityUnits (towerPadicField t v.val) e w)⁻¹)
      rw [← hw]
      exact hχ w⟩
  have hq : Continuous (projection S N) :=
    (RelativeWeilGroup.continuousProjection c B N).continuous.comp (S.toLevel N).continuous
  let _ : DiscreteTopology (N ≃ₐ[B] N) := ⟨rfl⟩
  obtain ⟨b, him, hval⟩ := reindex_image π hp hσ x a₀ hi y rfl rfl
  rw [← hz] at him
  obtain ⟨a, ha, he⟩ := central_lift (fun u => hσ (π u)) hq j z b him
  exact ⟨π, hπ, hp, z, s (), y, a, hz, rfl, rfl, ha,
    fun w => (he w).trans (congrFun hval w), hc⟩

set_option maxHeartbeats 1800000 in
theorem globalize : Statement := by
  intro F Ω _ _ _ _ _ p E K
  let := (padicField p).algebra
  intro f
  let := extensionAlgebra (padicField p) K f
  let := extensionAlgebra_finiteDimensional (padicField p) K f
  intro hK D θ σ hσ I hM r y a₀ hy
  let := Fintype.ofFinite (K.Carrier ≃ₐ[(padicField p).Carrier] K.Carrier)
  have hr := finiteGaloisQuotient_surjective (padicField p) K f hK
  obtain ⟨-, -, -, lift⟩ := LeviComparison.compare_classes hσ hM r hr
  obtain ⟨x, hx, hi⟩ := lift y a₀ hy
  let := K.canonicalTopologicalData.topology
  obtain ⟨e, he, _⟩ := weilReciprocityTheorems.1 _ K K.canonicalTopologicalData
  obtain ⟨-, φ, E₀, -, -, -, hφ, hd, hE, -, -, hall⟩ :=
    PadicSplitting.split.{0,0} (padicField p) K f hK e he σ hσ (Quotient.mk _ x)
  obtain ⟨B, _, _, _, _, _, _, t, N, hN, v, hv, ht, b, g, hb, hgf, hS⟩ :=
    FieldTower.realize p E K f E₀
  let L := padicFieldAt v.val ((residuePrime_eq t.val v.val).trans ht)
  let := L.algebra
  let := (padicFieldAt t.val ht).algebra
  obtain ⟨u, κ, hu, hk, hχ⟩ := transport t.val v ht (padicField p) K f b g hgf hK
    x.f φ (hall L g hS)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, t, N, hN, ⟨⟨⟨v⟩, fun w => hv.elim w v⟩⟩, ht, b, u, κ, hb, hu, ?_⟩
  intro c h S j hj
  let i : localWeilGroup (padicField t.val) →ₜ* localWeilGroup (padicField p) := u
  have hcont : Continuous r := (finiteGaloisQuotient (padicField p) K f hK).continuous
  have him := (CentralImage.centralize hσ r hcont (Quotient.mk _ x)).2 a₀ hi i
  obtain ⟨π, hπ, hp, z, s, z₀, a, hz, hf, hb', ha, ha', hc⟩ :=
    extend_pair N t.val v hv hσ (r.comp i.toMonoidHom) (hr.comp u.surjective)
      (x.pull i) (CentralImage.pull i a₀) him φ hφ hd hk hχ S j hj
  refine ⟨π, hπ, fun w => DFunLike.congr_fun hp w, z, z₀, a, hz, ?_, ?_,
    ha, ha', φ, s, hφ, hd, hc⟩
  · rw [← hx]
    exact hf
  · rw [← hx, hb']
    rfl

end Langlands.Stabilization.Local.FinitePlaceGlobalization
