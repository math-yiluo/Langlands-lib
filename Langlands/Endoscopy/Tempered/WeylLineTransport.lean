import Langlands.Endoscopy.GenericIntertwining.RealizesTransport
import Langlands.Endoscopy.Tempered.WeylRestrictionProof

/-! # Weyl lines across an isomorphism of groups

Let `e : H ≃ₜ* G` carry a parabolic `D'` of `H` onto a parabolic `D` of `G`, and let `a` be a
Weyl lift from `D` to itself. A `WeylLine` for `a` is a family `R z` of operators along a line
`z ↦ π z` of inducing representations. Each `R z` is given, after the normalizing scalar `r z`,
by the Weyl integral near the point `s`. Tested on flat sections, it is meromorphic on `S` and
continuous at `0`. Moving every `R z` to `H` gives a `WeylLine` for `a.transport t t` and the
restricted representations, for the subgroup `K.comap e` and every measure that
`a.transportQuotient t t` carries to the measure of `a`.

At the point `0`, `weylRestriction` compares the family on `G` with any family `T z` on `H` that
is a `WeylLine` for the transported lift on the same line, with the same normalizing scalar.
Every `T 0` agrees with the transport of `R 0` on the sections restricted from flat families,
and so do the self-maps formed with an extension and its transport. If every section at `0`
lies in a flat family, then `T 0` is the transport of `R 0`. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining HarmonicAnalysis.SmoothWeakIntegral

universe u v

variable {G H : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {e : H ≃ₜ* G} {D' : Parabolic H} {D : Parabolic G}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] in
/-- The line of inducing representations of the Levi of `D'` obtained from a line `π` of
inducing representations of the Levi of `D` by restriction along `t.leviEquiv`. -/
def transportLine (t : D'.Transport e D) (π : ℂ → Representation ℂ D.M V) :
    ℂ → Representation ℂ D'.M V :=
  fun z => (π z).comp t.leviEquiv.toMonoidHom

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
  [NonarchimedeanGroup H] in
@[simp] theorem transportLine_apply (t : D'.Transport e D) (π : ℂ → Representation ℂ D.M V)
    (z : ℂ) : transportLine t π z = (π z).comp t.leviEquiv.toMonoidHom :=
  rfl

/-- A flat family of sections on `G` restricts along `e` to a flat family on `H`, for every
subgroup of `H` that `e` carries into the subgroup of `G`. -/
theorem flat_transport (t : D'.Transport e D) {K : Subgroup G} {L : Subgroup H}
    (hL : ∀ k ∈ L, e k ∈ K) {π : ℂ → Representation ℂ D.M V} {f : ∀ z, D.sections (π z)}
    (hf : Flat D K π f) :
    Flat D' L (transportLine t π) (fun z => t.ind (π z) (f z)) :=
  fun z k hk => hf z (e k) (hL k hk)

/-- A flat family of sections on `H` for `K.comap e` comes from a flat family on `G` for `K`. -/
theorem flat_transport_symm (t : D'.Transport e D) {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V}
    {f : ∀ z, D'.sections (transportLine t π z)}
    (hf : Flat D' (K.comap e.toMonoidHom) (transportLine t π) f) :
    Flat D K π (fun z => (t.ind (π z)).symm (f z)) :=
  fun z k hk => hf z (e.symm k) (by
    change e (e.symm k) ∈ K
    rw [e.apply_symm_apply]
    exact hk)

/-- Moving each operator of a `WeylLine` along `e` gives a `WeylLine` for the transported lift
and the restricted representations, for the subgroup `K.comap e` and every measure `ν` that
`a.transportQuotient t t` carries to `μ`. -/
theorem WeylLine.transport {a : Lift D D} {t : D'.Transport e D}
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t t).domain] [BorelSpace (a.transport t t).domain]
    {μ : Measure a.domain} {ν : Measure (a.transport t t).domain}
    (hq : MeasurePreserving (a.transportQuotient t t) ν μ)
    {π : ℂ → Representation ℂ D.M V}
    {R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (a.act (π z)))}
    {K : Subgroup G} {s : ℂ} {S : Set ℂ} {r : ℂ → ℂ}
    (h : WeylLine a μ π R K s S r) :
    WeylLine (a.transport t t) ν (transportLine t π)
      (fun z => a.transportOperator t t (π z) (R z)) (K.comap e.toMonoidHom) s S r where
  integral := h.integral.mono fun z hz f x =>
    a.hasWeylIntegral_transport t t hq f x (hz ((t.ind (π z)).symm f) (e x))
  smooth := fun ℓ =>
    (h.smooth ⟨ℓ.val, (isSmoothVector_dual_comp_iff t.leviEquiv (π 0) ℓ.val).mp ℓ.property⟩).mono
      fun z hz => (isSmoothVector_dual_comp_iff t.leviEquiv (π z) ℓ.val).mpr hz
  regular := fun f hf x ℓ =>
    h.regular (fun z => (t.ind (π z)).symm (f z)) (flat_transport_symm t hf) (e x)
      ⟨ℓ.val, (isSmoothVector_dual_comp_iff t.leviEquiv (π 0) ℓ.val).mp ℓ.property⟩

/-- At the point `0`, a `WeylLine` `T` for the transported lift on the same line and with the
same normalizing scalar agrees with the transport of `R 0` on the restriction of `f 0`, for every
flat family `f` on `G`. The self-map of `T 0` with the transported extension is the restriction
of the self-map of `R 0`. -/
theorem WeylLine.transport_zero {a : Lift D D} {t : D'.Transport e D}
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t t).domain] [BorelSpace (a.transport t t).domain]
    {μ : Measure a.domain} {ν : Measure (a.transport t t).domain}
    (hq : MeasurePreserving (a.transportQuotient t t) ν μ)
    {π : ℂ → Representation ℂ D.M V}
    {R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (a.act (π z)))}
    {T : ∀ z, (D'.ind (transportLine t π z)).IntertwiningMap
      (D'.ind ((a.transport t t).act (transportLine t π z)))}
    {K : Subgroup G} {L : Subgroup H} {s : ℂ} {S : Set ℂ} {r : ℂ → ℂ}
    (hS : IsPreconnected S) (hs : s ∈ S) (h0 : 0 ∈ S) (hr : ∀ᶠ z in 𝓝[≠] s, r z ≠ 0)
    (hR : WeylLine a μ π R K s S r)
    (hT : WeylLine (a.transport t t) ν (transportLine t π) T L s S r)
    (hπ : IsSmooth (transportLine t π 0))
    (hcofinal : ∀ A : OpenSubgroup D'.M, ∃ B : OpenSubgroup D'.M,
      IsCompact (B : Set D'.M) ∧ B ≤ A)
    (hL : ∀ k ∈ L, e k ∈ K) {f : ∀ z, D.sections (π z)} (hf : Flat D K π f) :
    T 0 (t.ind (π 0) (f 0)) = a.transportOperator t t (π 0) (R 0) (t.ind (π 0) (f 0)) ∧
      ∀ A : (a.act (π 0)).Equiv (π 0),
        (a.transport t t).selfMap (transportLine t π 0) (T 0)
            (a.transportExtension t (π 0) A) (t.ind (π 0) (f 0)) =
          t.ind (π 0) (a.selfMap (π 0) (R 0) A (f 0)) := by
  have key := fun b : H => weylRestriction.{u, u, v, v} D D' a (a.transport t t) e.toMonoidHom
    t.radicalEquiv.toMulEquiv (e.apply_symm_apply a.rep) (fun _ => rfl) μ ν
    (a.transportQuotient t t).toMeasurableEquiv hq.map_eq (fun _ => rfl) π
    (transportLine t π) R T K L s S r hS hs h0 hr hR hT hπ hcofinal
    LinearMap.id
    (fun ℓ => (isSmoothVector_dual_comp_iff t.leviEquiv (π 0) ℓ.val).mp ℓ.property)
    f (fun z => t.ind (π z) (f z)) (e b) b hf (flat_transport t hL hf)
    (Eventually.of_forall fun z y => by
      change D.eval (π z) (f z) (e y * e b) = D.eval (π z) (f z) (e (y * b))
      rw [map_mul])
  constructor
  · apply Subtype.ext
    apply Subtype.ext
    funext b
    change D'.eval _ (T 0 (t.ind (π 0) (f 0))) b =
      D.eval (a.act (π 0)) (R 0 ((t.ind (π 0)).symm (t.ind (π 0) (f 0)))) (e b)
    rw [Representation.Equiv.symm_apply_apply]
    exact (key b).1.symm
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    funext b
    exact ((key b).2 A (a.transportExtension t (π 0) A) LinearMap.id
      (LinearMap.ext fun _ => rfl)).symm

/-- If every section at `0` lies in a flat family, then at the point `0` every `WeylLine` `T`
for the transported lift on the same line and with the same normalizing scalar is the transport
of `R 0`. -/
theorem WeylLine.transport_zero_eq {a : Lift D D} {t : D'.Transport e D}
    [MeasurableSpace a.domain] [BorelSpace a.domain]
    [MeasurableSpace (a.transport t t).domain] [BorelSpace (a.transport t t).domain]
    {μ : Measure a.domain} {ν : Measure (a.transport t t).domain}
    (hq : MeasurePreserving (a.transportQuotient t t) ν μ)
    {π : ℂ → Representation ℂ D.M V}
    {R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (a.act (π z)))}
    {T : ∀ z, (D'.ind (transportLine t π z)).IntertwiningMap
      (D'.ind ((a.transport t t).act (transportLine t π z)))}
    {K : Subgroup G} {L : Subgroup H} {s : ℂ} {S : Set ℂ} {r : ℂ → ℂ}
    (hS : IsPreconnected S) (hs : s ∈ S) (h0 : 0 ∈ S) (hr : ∀ᶠ z in 𝓝[≠] s, r z ≠ 0)
    (hR : WeylLine a μ π R K s S r)
    (hT : WeylLine (a.transport t t) ν (transportLine t π) T L s S r)
    (hπ : IsSmooth (transportLine t π 0))
    (hcofinal : ∀ A : OpenSubgroup D'.M, ∃ B : OpenSubgroup D'.M,
      IsCompact (B : Set D'.M) ∧ B ≤ A)
    (hL : ∀ k ∈ L, e k ∈ K)
    (hlifts : ∀ f₀ : D.sections (π 0), ∃ f : ∀ z, D.sections (π z), Flat D K π f ∧ f 0 = f₀) :
    T 0 = a.transportOperator t t (π 0) (R 0) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro g
  change D'.sections ((π 0).comp t.leviEquiv.toMonoidHom) at g
  obtain ⟨f, hf, hf0⟩ := hlifts ((t.ind (π 0)).symm g)
  have h := (WeylLine.transport_zero hq hS hs h0 hr hR hT hπ hcofinal hL hf).1
  rw [hf0, Representation.Equiv.apply_symm_apply] at h
  exact h

end Langlands.Endoscopy.Tempered
