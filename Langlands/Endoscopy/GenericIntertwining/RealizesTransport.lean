import Langlands.Endoscopy.GenericIntertwining.ParabolicTransport
import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Group.OpenHomLeftQuotient

/-! # Weyl integrals across an isomorphism of groups

Let `e : H ≃ₜ* G` carry decompositions `D'`, `E'` of `H` onto decompositions `D`, `E` of `G`,
and let `a` be a Weyl lift from `D` to `E`. The Weyl quotient of the transported lift
`a.transport t s` is homeomorphic to that of `a`, by `[y] ↦ [e y]`. If an intertwining operator
`J` is given by the Weyl integral of `a` for a measure `μ`, then its transport
`a.transportOperator t s π J` is given by the Weyl integral of `a.transport t s` for every
measure `ν` carried to `μ` by this homeomorphism. Weyl integrals determine the operator when the
inducing representation is smooth and the Levi has arbitrarily small compact open subgroups.
Hence an operator for `a.transport t s` given by its Weyl integral is the transport of one for
`a`. -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport HarmonicAnalysis.SmoothWeakIntegral

universe u v

section Smooth

variable {M M' : Type*} [Group M] [TopologicalSpace M] [Group M'] [TopologicalSpace M']
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The contragredient of the restriction along `φ` acts at `k` as the contragredient at
`φ k`. -/
theorem dual_comp_apply (φ : M' ≃ₜ* M) (ρ : Representation ℂ M V) (k : M') :
    Representation.dual (ρ.comp φ.toMonoidHom) k = ρ.dual (φ k) := by
  rw [Representation.dual_apply, Representation.dual_apply]
  simp only [MonoidHom.coe_comp, Function.comp_apply, map_inv]
  rfl

/-- A functional is smooth for the restriction of `ρ` along a continuous isomorphism exactly
when it is smooth for `ρ`. -/
theorem isSmoothVector_dual_comp_iff (φ : M' ≃ₜ* M) (ρ : Representation ℂ M V)
    (ℓ : Module.Dual ℂ V) :
    IsSmoothVector (Representation.dual (ρ.comp φ.toMonoidHom)) ℓ ↔ IsSmoothVector ρ.dual ℓ := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.comap φ.symm.toMonoidHom φ.symm.continuous, fun k => ?_⟩
    have h := hK ⟨φ.symm k, k.property⟩
    change Representation.dual (ρ.comp φ.toMonoidHom) (φ.symm k) ℓ = ℓ at h
    rw [dual_comp_apply, ContinuousMulEquiv.apply_symm_apply] at h
    exact h
  · rintro ⟨K, hK⟩
    refine ⟨K.comap φ.toMonoidHom φ.continuous, fun k => ?_⟩
    change Representation.dual (ρ.comp φ.toMonoidHom) (k : M') ℓ = ℓ
    rw [dual_comp_apply]
    exact hK ⟨φ k, k.property⟩

/-- Weak integrals are carried along a measure-preserving equivalence of the integration
spaces and a continuous isomorphism of the groups whose smooth dual tests them. -/
theorem hasIntegral_comp_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (φ : M' ≃ₜ* M) {ρ : Representation ℂ M V} (q : Y ≃ᵐ X) {μ : Measure X} {ν : Measure Y}
    (hq : MeasurePreserving q ν μ) {F : X → V} {w : V} (h : HasIntegral ρ μ F w) :
    HasIntegral (ρ.comp φ.toMonoidHom) ν (F ∘ q) w := by
  intro ℓ
  have hℓ := h ⟨ℓ.val, (isSmoothVector_dual_comp_iff φ ρ ℓ.val).mp ℓ.property⟩
  refine ⟨?_, ?_⟩
  · exact (hq.integrable_comp_emb q.measurableEmbedding).mpr hℓ.1
  · rw [← hℓ.2]
    exact hq.integral_comp' (fun x => ℓ.val (F x))

end Smooth

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The induced isomorphism of unipotent radicals. -/
def Parabolic.Transport.radicalEquiv {e : H ≃ₜ* G} {D' : Parabolic H} {D : Parabolic G}
    (t : D'.Transport e D) : D'.N ≃ₜ* D.N :=
  subgroupEquiv e t.radical

@[simp] theorem Parabolic.Transport.radicalEquiv_apply {e : H ≃ₜ* G} {D' : Parabolic H}
    {D : Parabolic G} (t : D'.Transport e D) (x : D'.N) :
    (t.radicalEquiv x : G) = e x := rfl

namespace Lift

variable {e : H ≃ₜ* G} {D' E' : Parabolic H} {D E : Parabolic G}

/-- The moved radical of the transported lift corresponds to that of `a` under the radical
isomorphism of `s`. -/
theorem transport_movedRadical (a : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E) :
    (movedRadical D'.N (a.transport t s).rep).subgroupOf E'.N =
      ((movedRadical D.N a.rep).subgroupOf E.N).comap s.radicalEquiv.toMonoidHom := by
  ext y
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe,
    transport_rep]
  rw [t.radical]
  change e ((e.symm a.rep)⁻¹ * (y : H) * (e.symm a.rep)⁻¹⁻¹) ∈ D.N ↔
    a.rep⁻¹ * e (y : H) * a.rep⁻¹⁻¹ ∈ D.N
  simp only [map_mul, map_inv, e.apply_symm_apply]

variable [NonarchimedeanGroup G] [NonarchimedeanGroup H]

/-- The Weyl quotient of the transported lift is homeomorphic to that of `a`, by
`[y] ↦ [e y]`. -/
def transportQuotient (a : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E) :
    (a.transport t s).domain ≃ₜ a.domain :=
  QuotientIntegration.leftQuotientHomeomorphOfOpenHom s.radicalEquiv.toMonoidHom _ _
    (a.transport_movedRadical t s) s.radicalEquiv.continuous s.radicalEquiv.isOpenMap
    (fun y => ⟨s.radicalEquiv.symm y, by
      change y * (s.radicalEquiv (s.radicalEquiv.symm y))⁻¹ ∈ _
      rw [ContinuousMulEquiv.apply_symm_apply, mul_inv_cancel]
      exact Subgroup.one_mem _⟩)

@[simp] theorem transportQuotient_mk (a : Lift D E) (t : D'.Transport e D)
    (s : E'.Transport e E) (y : E'.N) :
    a.transportQuotient t s (Quotient.mk _ y) = Quotient.mk _ (s.radicalEquiv y) := rfl

variable [LocallyCompactSpace G] [LocallyCompactSpace H]

/-- A Weyl integral of `a` at `e x`, for a section of the induced representation on `G`,
gives the Weyl integral of `a.transport t s` at `x`, with the same value, for the corresponding
section on `H` and every measure `ν` that `transportQuotient` carries to `μ`. -/
theorem hasWeylIntegral_transport (a : Lift D E) (t : D'.Transport e D) (s : E'.Transport e E)
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t s).domain] [BorelSpace (a.transport t s).domain]
    {π : Representation ℂ D.M V} {μ : Measure a.domain}
    {ν : Measure (a.transport t s).domain}
    (hq : MeasurePreserving (a.transportQuotient t s) ν μ)
    (f : D'.sections (π.comp t.leviEquiv.toMonoidHom)) (x : H) {v : V}
    (h : HasWeylIntegral π D.N E.N a.rep μ (D.eval π ((t.ind π).symm f)) (e x) v) :
    HasWeylIntegral (π.comp t.leviEquiv.toMonoidHom) D'.N E'.N (a.transport t s).rep ν
      (D'.eval (π.comp t.leviEquiv.toMonoidHom) f) x v := by
  obtain ⟨F, hF, hI⟩ := h
  refine ⟨F ∘ a.transportQuotient t s, fun y => ?_, ?_⟩
  · change F (Quotient.mk _ (s.radicalEquiv y)) = _
    rw [hF]
    change D'.eval (π.comp t.leviEquiv.toMonoidHom) f
        (e.symm (a.rep⁻¹ * ((s.radicalEquiv y : E.N) : G) * e x)) =
      D'.eval (π.comp t.leviEquiv.toMonoidHom) f ((e.symm a.rep)⁻¹ * (y : H) * x)
    rw [Parabolic.Transport.radicalEquiv_apply]
    simp only [map_mul, map_inv, e.symm_apply_apply]
  · exact hasIntegral_comp_equiv t.leviEquiv (a.transportQuotient t s).toMeasurableEquiv hq hI

/-- If `J` is given by the Weyl integral of `a` for `μ`, then the transported operator is given
by the Weyl integral of `a.transport t s` for every measure `ν` that `transportQuotient`
carries to `μ`. -/
theorem Realizes.transport {a : Lift D E} {t : D'.Transport e D} {s : E'.Transport e E}
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t s).domain] [BorelSpace (a.transport t s).domain]
    {π : Representation ℂ D.M V} {μ : Measure a.domain}
    {ν : Measure (a.transport t s).domain}
    (hq : MeasurePreserving (a.transportQuotient t s) ν μ)
    {J : (D.ind π).IntertwiningMap (E.ind (a.act π))} (hJ : a.Realizes π μ J) :
    (a.transport t s).Realizes (π.comp t.leviEquiv.toMonoidHom) ν
      (a.transportOperator t s π J) :=
  fun f x => a.hasWeylIntegral_transport t s hq f x (hJ ((t.ind π).symm f) (e x))

/-- Two operators given by the Weyl integral of the same lift for the same measure are equal,
when the inducing representation is smooth and every open subgroup of the Levi contains a
compact open subgroup. -/
theorem Realizes.unique {a : Lift D E} [MeasurableSpace a.domain]
    {π : Representation ℂ D.M V} {μ : Measure a.domain}
    (hcofinal : ∀ K : OpenSubgroup D.M, ∃ L : OpenSubgroup D.M,
      IsCompact (L : Set D.M) ∧ L ≤ K) (hπ : IsSmooth π)
    {J J' : (D.ind π).IntertwiningMap (E.ind (a.act π))}
    (hJ : a.Realizes π μ J) (hJ' : a.Realizes π μ J') : J = J' := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨F, hF, hI⟩ := hJ f g
  obtain ⟨F', hF', hI'⟩ := hJ' f g
  have hFF : F = F' := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => rw [hF, hF']
  rw [← hFF] at hI'
  exact HasIntegral.unique hcofinal hπ hI hI'

/-- An operator for the transported lift given by its Weyl integral for `ν` is the transport of
an operator for `a` given by its Weyl integral for the image measure. -/
theorem transportOperator_eq_of_realizes {a : Lift D E} {t : D'.Transport e D}
    {s : E'.Transport e E}
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t s).domain] [BorelSpace (a.transport t s).domain]
    {π : Representation ℂ D.M V} {μ : Measure a.domain}
    {ν : Measure (a.transport t s).domain}
    (hq : MeasurePreserving (a.transportQuotient t s) ν μ)
    (hcofinal : ∀ K : OpenSubgroup D'.M, ∃ L : OpenSubgroup D'.M,
      IsCompact (L : Set D'.M) ∧ L ≤ K) (hπ : IsSmooth (π.comp t.leviEquiv.toMonoidHom))
    {J : (D.ind π).IntertwiningMap (E.ind (a.act π))} (hJ : a.Realizes π μ J)
    {R : (D'.ind (π.comp t.leviEquiv.toMonoidHom)).IntertwiningMap
      (E'.ind ((a.transport t s).act (π.comp t.leviEquiv.toMonoidHom)))}
    (hR : (a.transport t s).Realizes (π.comp t.leviEquiv.toMonoidHom) ν R) :
    a.transportOperator t s π J = R :=
  Realizes.unique hcofinal hπ (hJ.transport hq) hR

end Lift

end Langlands.Endoscopy.GenericIntertwining
