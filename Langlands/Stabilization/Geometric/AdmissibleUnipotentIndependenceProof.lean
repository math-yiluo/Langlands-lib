import Langlands.Stabilization.Geometric.AdmissibleUnipotentIndependence
import Langlands.Stabilization.Geometric.WeylGeometryProof
import Langlands.Stabilization.Geometric.AdmissiblePolynomialCutProof
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility

/-! # Admissible replacement and independence over the identity -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- At the identity the shifted adjoint characteristic polynomial is `X ^ d`,
with `d` the dimension of the Lie algebra. -/
theorem weylPolynomial_one {k : Type u} [Field k] {Q : GroupScheme (Spec (CommRingCat.of k))}
    (hQ : IsConnectedReductive Q) :
    weylPolynomial hQ 1 = Polynomial.X ^ (weylPolynomial hQ 1).natDegree := by
  let := hQ.isAffineHom
  let := hQ.smooth
  have h : weylPolynomial hQ 1 = Polynomial.X ^ Module.finrank k (Additive (lieKernel Q k)) := by
    unfold weylPolynomial
    simp only [MonObj.comp_one, map_one, sub_self, LinearMap.charpoly_zero]
  rw [h, Polynomial.natDegree_X_pow]

namespace AdmissibleUnipotentIndependence

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

/-- The degree of the shifted adjoint characteristic polynomial on one local component. -/
def identityDegree (G : GlobalKGroup F) (w : Place F) (i : (G.localGroup w).Index) : ℕ :=
  (weylPolynomial ((G.localGroup w).component i).reductive 1).natDegree

theorem weylTuple_one (G : GlobalKGroup F) (S : Finset (Place F)) (j : G.Indices S) (w : S) :
    G.weylTuple S ⟨j, 1⟩ w = Polynomial.X ^ identityDegree G w.val (j w) := by
  change (weylPolynomial ((G.localGroup w.val).component (j w)).reductive 1).map _ = _
  rw [weylPolynomial_one, Polynomial.map_pow, Polynomial.map_X]
  rfl

/-- On a class whose semisimple class is the identity class, the Weyl tuple is
that of the identity in some tuple of components. -/
theorem weylTuple_of_identity {c s : Set (G.Points S)}
    (hc : Z.HasSemisimpleClass (Z.domain S) c s) (hs : Z.IsIdentityClass (Z.domain S) s)
    {x : G.Points S} (hx : x ∈ c) :
    ∃ j : G.Indices S, G.weylTuple S x = G.weylTuple S ⟨j, 1⟩ := by
  obtain ⟨j, y, t, rfl, rfl, hj⟩ := hc
  obtain ⟨j', he⟩ := hs
  refine ⟨j', ?_⟩
  rw [GlobalCentralTorus.weylTuple_of_mem_orbit hx]
  have h1 : G.weylTuple S ⟨j, y.val⟩ = G.weylTuple S ⟨j, t.val⟩ := by
    funext w
    change (weylPolynomial ((G.localGroup w.val).component (j w)).reductive (y.val w)).map _ =
      (weylPolynomial ((G.localGroup w.val).component (j w)).reductive (t.val w)).map _
    rw [(weylGeometry.1 _ ((G.localGroup w.val).component (j w))).1 _ _ (hj w)]
  have h2 : (⟨j, t.val⟩ : G.Points S) ∈ Z.orbit (Z.domain S) j' 1 := by
    rw [← he]
    exact Z.mem_orbit _ j t.val
  rw [h1, GlobalCentralTorus.weylTuple_of_mem_orbit h2]

private theorem degree_bound (G : GlobalKGroup F) (w : S) :
    ∃ d : ℕ, ∀ x : G.Points S, (G.weylTuple S x w).natDegree ≤ d := by
  let H := G.localGroup w.val
  let _ := H.finite
  let _ := Fintype.ofFinite H.Index
  refine ⟨Finset.univ.sup (identityDegree G w.val), fun x => ?_⟩
  unfold GlobalKGroup.weylTuple
  apply Polynomial.natDegree_map_le.trans
  have h : (weylPolynomial (H.component (x.1 w)).reductive (x.2 w)).natDegree =
      identityDegree G w.val (x.1 w) := by
    let _ := (H.component (x.1 w)).reductive.isAffineHom
    let _ := (H.component (x.1 w)).reductive.smooth
    unfold identityDegree weylPolynomial
    rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
  rw [h]
  exact Finset.le_sup (f := identityDegree G w.val) (Finset.mem_univ (x.1 w))

private theorem bounds (hr : Z.WeylRegularity S) (ht : T.CompactModTorus) (f : T.space) :
    CompactCoefficientBounds F S (G.weylTuple S '' T.support f) := by
  let _ := GeometricTests.domainTopology Z S
  obtain ⟨C, hc, hs⟩ := ht f
  intro n
  let c (y : Z.Domain S) (w : S) := (G.weylTuple S (GeometricTests.forgetHeight Z S y) w).coeff n
  have h : Continuous c := continuous_pi fun w => (continuous_apply n).comp (hr.1 w)
  refine ⟨c '' C, hc.image h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, t, rfl⟩ := hs x hx
  rw [hr.2 y t]
  exact ⟨y, hy, rfl⟩

private theorem cut_support (hr : Z.WeylRegularity S) (w : S)
    {U : Set (ℕ → placeCompletion F w.val)} (hu : IsClopen U) (f g : T.space)
    (hg : g.val = ((G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U).indicator f.val) :
    T.support g ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∈ U} ∧
    T.support (f - g) ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∉ U} := by
  let _ := GeometricTests.domainTopology Z S
  let A := (G.weylCoefficients S w ∘ GeometricTests.forgetHeight Z S) ⁻¹' U
  have ha : IsClopen A := hu.preimage (hr.1 w)
  have h₁ : Function.support g.val ⊆ Function.support f.val ∩ A := by
    intro x h
    change g.val x ≠ 0 at h
    rw [hg] at h
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx] at h
      exact ⟨h, hx⟩
    · exact (h (Set.indicator_of_notMem hx _)).elim
  have h₂ : Function.support (f - g).val ⊆ Function.support f.val ∩ Aᶜ := by
    intro x h
    change f.val x - g.val x ≠ 0 at h
    rw [hg] at h
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, sub_self] at h
      exact (h rfl).elim
    · rw [Set.indicator_of_notMem hx, sub_zero] at h
      exact ⟨h, hx⟩
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, closure_mono (h₁.trans Set.inter_subset_left) hx, rfl⟩,
      closure_minimal (h₁.trans Set.inter_subset_right) ha.isClosed hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, closure_mono (h₂.trans Set.inter_subset_left) hx, rfl⟩,
      closure_minimal (h₂.trans Set.inter_subset_right) ha.compl.isClosed hx⟩

private theorem cut_null (w : S) (hker : D.StableFibreKernels w)
    (U : Set (ℕ → placeCompletion F w.val)) {f g : T.space}
    (hg : T.support g ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∈ U})
    (hd : T.support (f - g) ⊆ {x ∈ T.support f | G.weylCoefficients S w x ∉ U})
    (hf : f ∈ D.stablyNull) : g ∈ D.stablyNull := by
  obtain ⟨B, hb, h⟩ := hker
  apply (h g).mpr
  intro L hL
  obtain ⟨a, ha⟩ := hb L hL
  by_cases hu : a ∈ U
  · have he := ha (f - g) (Set.disjoint_left.mpr fun x hx he => (hd hx).2
      ((show G.weylCoefficients S w x = a from he).symm ▸ hu))
    rw [map_sub, sub_eq_zero] at he
    exact he.symm.trans ((h f).mp hf L hL)
  · exact ha g (Set.disjoint_left.mpr fun x hx he => hu
      ((show G.weylCoefficients S w x = a from he) ▸ (hg hx).2))

/-- The cut test: admissible, with the same values under the invariant basis of
the part, and stably null when the original test is. -/
theorem replacement (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (hcompact : T.CompactModTorus) (hcut : T.WeylCutoffs ⟨Sum.inr v, hv⟩)
    (p : ζ.Part S) (hunip : ∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ D.Γunip) (f : T.space) :
    ∃ g ∈ T.adm, (∀ i : D.gamma p, (D.A p i).val (f - g) = 0) ∧
      (D.StableFibreKernels ⟨Sum.inr v, hv⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) := by
  let w : S := ⟨Sum.inr v, hv⟩
  have hr : Z.WeylRegularity S := weylGeometry.2 F G Z S
  let H := G.localGroup w.val
  let _ := H.finite
  let A : Set (Polynomial F) :=
    Set.range fun i : H.Index => Polynomial.X ^ identityDegree G w.val i
  have hA : A.Finite := Set.finite_range _
  have inj := localizePolynomial_injective F S ⟨_, hv⟩
  have hadm : Admissible F S (localizePolynomial F S '' A) := by
    refine ⟨T.arch, ?_, ?_⟩
    · rintro ⟨q, ⟨i, rfl⟩, hq⟩
      have h0 : localizePolynomial F S 0 = 0 := by
        funext t
        exact Polynomial.map_zero _
      exact pow_ne_zero _ Polynomial.X_ne_zero (inj (hq.trans h0.symm))
    · rintro q ⟨_, ⟨i, rfl⟩, hq⟩ _ t _
      rw [← inj hq]
      simp [Polynomial.trailingCoeff]
  let C := G.weylTuple S '' T.support f
  obtain ⟨d, hd⟩ := degree_bound G w
  have hb : ∃ d : ℕ, ∀ y ∈ C, (y w).natDegree ≤ d := by
    refine ⟨d, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hd x
  obtain ⟨U, hu, hkeep, hAdm⟩ :=
    (admissiblePolynomialCut F S T.arch v hv C (bounds hr hcompact f) hb).2 A hA hadm
  let g : T.space := ⟨_, hcut U hu f⟩
  obtain ⟨hg, hdiff⟩ := cut_support hr w hu f g rfl
  refine ⟨g, ?_, ?_, fun hker hf => cut_null w hker U hg hdiff hf⟩
  · change Admissible F S (G.weylTuple S '' T.support g)
    apply hAdm.mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, (hg hx).1, rfl⟩, (hg hx).2⟩
  · intro i
    obtain ⟨E, -, hE, hvan⟩ := D.supported ⟨p, i⟩
    apply hvan
    apply Set.disjoint_left.mpr
    intro x hx hxE
    obtain ⟨c, hcE, hxc⟩ := Set.mem_sUnion.mp hxE
    obtain ⟨j, hj⟩ := weylTuple_of_identity (hE c hcE) (hunip i) hxc
    apply (hdiff hx).2
    unfold GlobalKGroup.weylCoefficients
    rw [hj, weylTuple_one]
    have hk := hkeep _ ⟨j w, rfl⟩
    simp only [localizePolynomial, Polynomial.map_pow, Polynomial.map_X] at hk
    exact hk

end AdmissibleUnipotentIndependence

open AdmissibleUnipotentIndependence in
/-- Admissible replacement and the two independence assertions over the identity. -/
theorem admissibleUnipotentIndependence
    (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
    (T : GeometricTests ζ S) (D : DistributionBasis ζ S T)
    (v : FinitePlace F) (hv : Sum.inr v ∈ S)
    (hcompact : T.CompactModTorus) (hcut : T.WeylCutoffs ⟨Sum.inr v, hv⟩)
    (p : ζ.Part S) (hunip : ∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ D.Γunip) :
    AdmissibleUnipotentIndependenceStatement F G Z ζ S T D v hv hcompact hcut p hunip := by
  have hall : ∀ f : T.space, ∃ g ∈ T.adm, (∀ L : D.U p, L.val g = L.val f) ∧
      (D.StableFibreKernels ⟨Sum.inr v, hv⟩ → f ∈ D.stablyNull → g ∈ D.stablyNull) := by
    intro f
    obtain ⟨g, hg, hi, hn⟩ := replacement (D := D) v hv hcompact hcut p hunip f
    refine ⟨g, hg, fun L => ?_, hn⟩
    have h := (D.A p).ext (f₁ := (LinearMap.applyₗ (f - g)).comp (D.U p).subtype)
      (f₂ := 0) (fun i => hi i)
    have hL : L.val (f - g) = 0 := LinearMap.congr_fun h L
    rw [map_sub, sub_eq_zero] at hL
    exact hL.symm
  refine ⟨hall, ?_, ?_⟩
  · let Φ : D.U p →ₗ[ℂ] (↥T.adm → ℂ) :=
      LinearMap.pi fun f : ↥T.adm => (LinearMap.applyₗ f.val).comp (D.U p).subtype
    have hker : LinearMap.ker Φ = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro L hL
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      obtain ⟨g, hg, he, -⟩ := hall f
      rw [← he L]
      exact congrFun hL ⟨g, hg⟩
    exact (D.A p).linearIndependent.map' Φ hker
  · intro hspan hfib
    let s : Set (D.delta p) := {i | (⟨p, i⟩ : D.ΔE) ∈ D.Δ}
    let Ψ : D.U p →ₗ[ℂ] (↥(T.adm ⊓ D.stablyNull) → ℂ) :=
      LinearMap.pi fun f : ↥(T.adm ⊓ D.stablyNull) =>
        (LinearMap.applyₗ f.val).comp (D.U p).subtype
    have hli : LinearIndependent ℂ (fun i : {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} =>
        D.B p i.val) :=
      (D.B p).linearIndependent.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun i : {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} =>
        D.B p i.val) = D.B p '' sᶜ := by
      ext L
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have hdisj : Disjoint (Submodule.span ℂ (Set.range fun i :
        {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} => D.B p i.val)) (LinearMap.ker Ψ) := by
      rw [hrange, Submodule.disjoint_def]
      intro L hL hk
      have hnull : D.stablyNull ≤ LinearMap.ker L.val := by
        intro f hf
        obtain ⟨g, hg, he, hn⟩ := hall f
        change L.val f = 0
        rw [← he L]
        exact congrFun (LinearMap.mem_ker.mp hk) ⟨g, hg, hn hfib hf⟩
      have hs := (hspan p L).mp hnull
      exact Submodule.disjoint_def.mp
        ((D.B p).linearIndependent.disjoint_span_image (disjoint_compl_right (a := s))) L hs hL
    have h := hli.map hdisj
    have e : (⇑Ψ ∘ fun i : {i : D.delta p // (⟨p, i⟩ : D.ΔE) ∉ D.Δ} => D.B p i.val) =
        fun i f => (D.B p i.val).val f.val := by
      funext i f
      rfl
    rw [e] at h
    exact h

end Langlands.Stabilization.Geometric
