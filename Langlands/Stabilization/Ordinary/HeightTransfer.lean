import Langlands.Stabilization.Ordinary.HeightRows

/-! # Realized transfers on the height domains -/

noncomputable section

open CategoryTheory MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.HeightRows

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

section Normalization

/-- The representative formula on the two height domains. -/
def OrbitalEquations {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    (f : Z.Domain V → ℂ) (g : T.central.torus.Domain V → ℂ) : Prop :=
  ∀ j ∈ relevant D V, targetStable T V D.stable (rowTarget D V j) g =
    ∑ x ∈ sources D V j, factor D V j x * sourceOrbital T V D.ordinary x f

/-- For every row whose target tuple lies in the height domain, the normalized lifts of some
regular stable class sum to a nonzero multiple of the stable orbital integral at the target
tuple of the row on tests supported on the designated tuple. -/
def RowNormalization {T : TransferSetup R ζ} (D : TransferData T) (V : Finset (Place F))
    {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} (N : B.RegularNormalization) : Prop :=
  ∀ j ∈ relevant D V, ∃ (δ : T.targetCharacter.RegularStableClass V) (a : ℂˣ),
    ∀ f : tests.space, OnTarget T V f.val →
      ∑ c, (N.lifts δ).value c f = (a : ℂ) * targetStable T V D.stable (rowTarget D V j) f.val

/-- A stably null test supported on the designated tuple has vanishing stable orbital integrals at the target tuples of the rows
in the height domain. -/
theorem targetStable_eq_zero {T : TransferSetup R ζ} {D : TransferData T}
    {V : Finset (Place F)} {tests : GeometricTests T.targetCharacter V}
    {B : DistributionBasis T.targetCharacter V tests} {N : B.RegularNormalization}
    (hR : RowNormalization D V N) {φ : tests.space} (hφ : φ ∈ B.stablyNull)
    (hOn : OnTarget T V φ.val) :
    ∀ j ∈ relevant D V, targetStable T V D.stable (rowTarget D V j) φ.val = 0 := by
  intro j hj
  obtain ⟨δ, a, h⟩ := hR j hj
  have h0 := (N.null φ).mp hφ δ
  rw [h φ hOn] at h0
  exact (mul_eq_zero.mp h0).resolve_left a.ne_zero

end Normalization

section Realized

variable {V : Finset (Place F)} {Ts : GeometricTests ζ V} {Db : DistributionBasis ζ V Ts}
  {c : ProperClass S V}

/-- The realized transfer whose restriction maps are the realizations on the height domains
and whose rows are those with target tuple in the height domain; its compatibility is
`compatible`. -/
def heightTransfer (rep : S.RealizedRepresentative c.val.toEell)
    (setup : TransferSetup rep.realization ζ) (qs : IsQuasiSplit (setup.aux.H.component setup.aux.index).G)
    (data : TransferData setup) (good : data.exceptional ⊆ V)
    (tests : GeometricTests setup.targetCharacter V)
    (basis : DistributionBasis setup.targetCharacter V tests) (image : ↥basis.Δ → Option Db.ΔE)
    (harch : ∀ w, Sum.inl w ∈ V) (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) (N : basis.RegularNormalization) (hc : ImageCompatible setup)
    (hd : ∀ v : V, TorusDensity setup v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (data.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (data.stable.atPlace v.val).measures)
    (hN : StableNormalization setup V data.stable N)
    (src : setup.source.At V →ₗ[ℂ] Ts.space) (hsrc : ∀ f, (src f).val = sourceRealize setup V harch f)
    (tgt : setup.target.At V →ₗ[ℂ] tests.space)
    (htgt : ∀ g, (tgt g).val = targetRealize setup V harch g) : RealizedTransfer Db c where
  rep := rep
  setup := setup
  qs := qs
  data := data
  good := good
  tests := tests
  basis := basis
  image := image
  src := src
  tgt := tgt
  rows := relevant data V
  compatible := compatible data V harch hS hT hD N rep.property.2 hc hd hσs hσt htorus hN src hsrc
    tgt htgt

variable (A : RealizedTransfer Db c)

/-- The value of the transferred evaluation on the image of the source restriction is the
stable class of any test matching the source. -/
theorem onRange_eq_of_match (H : A.data.Hypotheses) {a : A.setup.source.At V}
    {g : A.tests.space} (h : A.Match (A.src a) g) :
    A.compatible.onRange H A.good (A.src.rangeRestrict a) = A.basis.stablyNull.mkQ g := by
  obtain ⟨a₀, b, ha, hb, hg⟩ := h
  have e : A.src.rangeRestrict a = A.src.rangeRestrict a₀ := Subtype.ext ha.symm
  rw [e, A.compatible.onRange_match H A.good hb]
  exact ((Submodule.Quotient.eq _).mpr hg).symm

/-- A given finite transfer from `a` to `b` gives a matching pair after realization. -/
theorem match_of_transfer {a : A.setup.source.At V} {b : A.setup.target.At V}
    (h : IsTransferAt A.data V a b) : A.Match (A.src a) (A.tgt b) :=
  ⟨a, b, rfl, h, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- Under the transfer hypotheses and surjectivity of the source restriction, every
source test has a match. -/
theorem exists_match (H : A.data.Hypotheses) (hs : Function.Surjective A.src) (f : Ts.space) :
    ∃ g, A.Match f g := by
  obtain ⟨a, rfl⟩ := hs f
  obtain ⟨b, hb⟩ := A.data.existsAt H A.good a
  exact ⟨A.tgt b, match_of_transfer A hb⟩

/-- Admissible lifts and the transfer hypotheses give admissible matches for
admissible sources. -/
theorem exists_admissible_match (H : A.data.Hypotheses) (hA : A.AdmissibleLift H)
    {f : Ts.space} (hf : f ∈ Ts.adm) : ∃ g ∈ A.tests.adm, A.Match f g := by
  obtain ⟨a, ⟨g, hg, hpull⟩, rfl⟩ := hA hf
  obtain ⟨b, hb⟩ := A.data.existsAt H A.good a
  refine ⟨g, hg, a, b, rfl, hb, ?_⟩
  have e : A.basis.stablyNull.mkQ g = A.basis.stablyNull.mkQ (A.tgt b) :=
    hpull.trans (A.compatible.pull_match H hb)
  exact (Submodule.Quotient.eq _).mp e

/-- Both existence conditions of `AuxiliaryTransfer.HasTransfer` for the geometric auxiliary
data of a realized transfer. -/
theorem hasTransfer (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F)) (H : A.data.Hypotheses)
    (hs : Function.Surjective A.src) (hA : A.AdmissibleLift H) :
    (A.auxiliary hR hQ hP).HasTransfer :=
  ⟨fun f => exists_match A H hs f, fun _ hf => exists_admissible_match A H hA hf⟩

/-- Two tests matching the same source differ by a stably null test. -/
theorem sub_mem_of_match {f : Ts.space} {g g' : A.tests.space} (h : A.Match f g)
    (h' : A.Match f g') : g - g' ∈ A.basis.stablyNull := by
  obtain ⟨a, b, rfl, hb, hg⟩ := h
  obtain ⟨a', b', ha', hb', hg'⟩ := h'
  have e : A.basis.stablyNull.mkQ (A.tgt b) = A.basis.stablyNull.mkQ (A.tgt b') :=
    A.compatible.eq_of_match ha'.symm hb hb'
  have hbb : A.tgt b - A.tgt b' ∈ A.basis.stablyNull := (Submodule.Quotient.eq _).mp e
  have := Submodule.add_mem _ (Submodule.sub_mem _ hg hg') hbb
  convert this using 1
  abel

/-- A test differing from a matching test by a stably null test also matches. -/
theorem match_of_sub_mem {f : Ts.space} {g g' : A.tests.space} (h : A.Match f g)
    (hg : g - g' ∈ A.basis.stablyNull) : A.Match f g' := by
  obtain ⟨a, b, rfl, hb, h0⟩ := h
  refine ⟨a, b, rfl, hb, ?_⟩
  have := Submodule.sub_mem _ h0 hg
  convert this using 1
  abel

variable (harch : ∀ w, Sum.inl w ∈ V)

/-- Finite transfer gives the orbital equations for the realized pair. -/
theorem equations_of_transfer (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hc : ImageCompatible A.setup)
    (hσs : ∀ v : V, SigmaFiniteQuotients (A.data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (A.data.stable.atPlace v.val).measures)
    {a : A.setup.source.At V} {b : A.setup.target.At V} (h : IsTransferAt A.data V a b) :
    OrbitalEquations A.data V (sourceRealize A.setup V harch a)
      (targetRealize A.setup V harch b) := by
  intro j hj
  rw [← hT A.data V harch hσt j hj, ← hS A.data V harch hc hσs j hj]
  exact h.2 j

/-- Geometric matching of an arbitrary pair means that the source lifts and the target
has a stably equal realized representative satisfying the orbital equations. -/
theorem match_iff_exists_representative (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) (H : A.data.Hypotheses) (hc : ImageCompatible A.setup)
    (hd : ∀ v : V, TorusDensity A.setup v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (A.data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (A.data.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (A.data.stable.atPlace v.val).measures)
    (N : A.basis.RegularNormalization) (hN : StableNormalization A.setup V A.data.stable N)
    (hsrc : ∀ f, (A.src f).val = sourceRealize A.setup V harch f)
    (htgt : ∀ g, (A.tgt g).val = targetRealize A.setup V harch g)
    (f : Ts.space) (g : A.tests.space) :
    A.Match f g ↔ f ∈ LinearMap.range A.src ∧ ∃ b : A.setup.target.At V,
      g - A.tgt b ∈ A.basis.stablyNull ∧
        OrbitalEquations A.data V f.val (targetRealize A.setup V harch b) := by
  constructor
  · rintro ⟨a, b, rfl, hb, hg⟩
    refine ⟨⟨a, rfl⟩, b, hg, ?_⟩
    rw [hsrc]
    exact equations_of_transfer A harch hS hT hc hσs hσt hb
  · rintro ⟨⟨a, rfl⟩, b, hg, he⟩
    obtain ⟨b₀, hb⟩ := A.data.existsAt H A.good a
    refine ⟨a, b₀, rfl, hb, ?_⟩
    rw [← sub_add_sub_cancel g (A.tgt b) (A.tgt b₀)]
    apply Submodule.add_mem _ hg
    rw [← map_sub]
    refine mem_stablyNull A.data V harch hT hD N A.rep.property.2 hd htorus hσt hN (htgt _) ?_
    intro j hj
    have hb2 : targetRow A.data V j b₀ = sourceRow A.data V j a := hb.2 j
    rw [map_sub, hb2, hT A.data V harch hσt j hj, he j hj, hsrc,
      ← hS A.data V harch hc hσs j hj, sub_self]

/-- On realized tests, matching is the system of orbital equations at the rows whose target
tuples lie in the height domain: the stable orbital integral of the target at the target tuple
of each such row is the sum of the transfer factors times the normalized orbital integrals of
the source over the rational classes of the row. -/
theorem match_iff (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) (H : A.data.Hypotheses) (hc : ImageCompatible A.setup)
    (hd : ∀ v : V, TorusDensity A.setup v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (A.data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (A.data.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (A.data.stable.atPlace v.val).measures)
    (N : A.basis.RegularNormalization) (hN : StableNormalization A.setup V A.data.stable N)
    (hR : RowNormalization A.data V N)
    (hsrc : ∀ f, (A.src f).val = sourceRealize A.setup V harch f)
    (htgt : ∀ g, (A.tgt g).val = targetRealize A.setup V harch g)
    (a : A.setup.source.At V) (b : A.setup.target.At V) :
    A.Match (A.src a) (A.tgt b) ↔ ∀ j ∈ relevant A.data V,
      targetStable A.setup V A.data.stable (rowTarget A.data V j)
          (targetRealize A.setup V harch b) =
        ∑ x ∈ sources A.data V j, factor A.data V j x *
          sourceOrbital A.setup V A.data.ordinary x (sourceRealize A.setup V harch a) := by
  constructor
  · rintro ⟨a₀, b₀, ha, hb, hg⟩ j hj
    have hb2 : targetRow A.data V j b₀ = sourceRow A.data V j a₀ := hb.2 j
    have hOn : OnTarget A.setup V (A.tgt b - A.tgt b₀).val := by
      rw [← map_sub, htgt]
      exact targetRealize_onTarget A.setup V harch _
    have hz := targetStable_eq_zero hR hg hOn j hj
    rw [← map_sub, htgt, ← hT A.data V harch hσt j hj, map_sub] at hz
    rw [← hT A.data V harch hσt j hj, ← hsrc, ← ha, hsrc, ← hS A.data V harch hc hσs j hj,
      ← hb2]
    exact sub_eq_zero.mp hz
  · intro h
    apply (match_iff_exists_representative A harch hS hT hD H hc hd hσs hσt htorus N hN
      hsrc htgt _ _).mpr
    exact ⟨⟨a, rfl⟩, b, by rw [sub_self]; exact Submodule.zero_mem _, by rw [hsrc]; exact h⟩

end Realized

end Langlands.Stabilization.Ordinary.HeightRows
