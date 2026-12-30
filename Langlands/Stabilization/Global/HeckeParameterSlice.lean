import Langlands.Stabilization.Global.HeckeFromMWParameters
import Langlands.Stabilization.Spectral.AdelicTestTypesProof

/-! # The trace at a parameter by restriction of the coefficient vector -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin HeckeRealization HeckeDisplayed
open Spectral.AdelicTwist.Stability
universe r u v w k

namespace HeckeParameterSlice
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} (Φ : HeckeParameter X E C n) (S : AdelicSpectrum.{v,w} T K ram I)
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {N : AdelicSpectralNorms T}
  {d : I → ℂ} {O : AutomorphicModel X.D} {i : I}
  {V : Finset (FinitePlace F)} {c : K.Character V}
  {ν : CanonicalInfinitesimalCharacter F X.G T.smooth}

/-- A reading of the parameter on a single constituent, at some level. -/
def Reads (i : I) (ψ : LinearParameters C n) : Prop :=
  ∃ V, X.V ⊆ V ∧ ∃ (c : K.Character V) (a : X.U.CAAt X.D V),
    (S.rep i).HasSphericalLabel K V c ∧ AdelicLevels.Realizes c a.val ∧ Φ.c ψ = classOf a

/-- Retain all terms with this parameter, with their original coefficients. -/
def coeff (d : I → ℂ) (ψ : LinearParameters C n) : I → ℂ :=
  {i | Reads Φ S i ψ}.indicator d

variable {Φ S} (H : HeckeSpectralImage.Inputs Φ B N d)

omit [IsAffineHom X.G.X.hom] in
theorem part_at (hd : d i ≠ 0) (hc : (S.rep i).HasSphericalLabel K V c) :
    S.part d V (S.infinitesimal i) c i ≠ 0 := by
  simpa [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hc] using hd

include H in
theorem unique (hd : d i ≠ 0) {ψ φ : LinearParameters C n}
    (hψ : Reads Φ S i ψ) (hφ : Reads Φ S i φ) : ψ = φ := by
  obtain ⟨s, hs⟩ := H.blocks i hd
  have eq (p : LinearParameters C n) (hp : Reads Φ S i p) : p.val.val = s := by
    obtain ⟨W, hw, b, a, hb, ha, he⟩ := hp
    exact H.rigid W a _ _ ((Φ.fits_family p).congr he) (hs W hw b a hb ha)
  exact Subtype.ext (Subtype.ext ((eq ψ hψ).trans (eq φ hφ).symm))

include H in
theorem identified (hV : X.V ⊆ V) (a : X.U.CAAt X.D V) (ha : AdelicLevels.Realizes c a.val)
    (hi : S.part d V ν c i ≠ 0) (ψ : LinearParameters C n) :
    Reads Φ S i ψ ↔ Φ.c ψ = classOf a := by
  obtain ⟨hd, _, hc⟩ := HeckeConstituent.labels S hi
  refine ⟨fun hψ => ?_, fun he => ⟨V, hV, c, a, hc, ha, he⟩⟩
  obtain ⟨φ, hφ, _⟩ := H.pair_image hV a ha (fun h => hi (congrFun h i))
  rw [unique H hd hψ (show Reads Φ S i φ from ⟨V, hV, c, a, hc, ha, hφ.2⟩)]
  exact hφ.2

include H in
theorem size (hd : d i ≠ 0) {ψ : LinearParameters C n} (hψ : Reads Φ S i ψ) :
    N.imaginarySize (S.infinitesimal i) = Φ.t ψ := by
  obtain ⟨W, hw, b, a, hb, ha, he⟩ := hψ
  obtain ⟨_, h⟩ := H.weights
  exact (h i hd).1 _ ((h i hd).2 W hw b a hb ha ψ he)

include H in
theorem exists_unique (hC : X.TestChart T K) (hd : d i ≠ 0)
    (ho : HeckeConstituent.FromForms O (S.rep i)) :
    ∃! ψ, Reads Φ S i ψ := by
  obtain ⟨Y, Z, hY, ⟨M⟩⟩ := ho
  have : IsSimpleModule T.TestAlgebra (S.rep i).core := (S.irreducible i).2
  have : Nontrivial (S.rep i).core := IsSimpleModule.nontrivial T.TestAlgebra _
  obtain ⟨x, hx⟩ := exists_ne (0 : (S.rep i).core)
  obtain ⟨f, hf, hf'⟩ := M.image x.property
  obtain ⟨W, hw⟩ := HeckeConstituent.smooth_level K f
  let U := X.V ∪ W
  have hU : X.V ⊆ U := Finset.subset_union_left
  have hu : (S.rep i).UnramifiedOff K U := by
    refine ⟨M.L f, fun e => hx (Subtype.ext (hf'.symm.trans e)), fun b hb => ?_⟩
    rw [← M.equivariant b hb.1 f hf, hw b (outside_antitone K.L Finset.subset_union_right hb)]
  obtain ⟨b, hb⟩ := S.spherical i U (H.aligned.ramified.trans hU) hu
  have hp : S.part d U (S.infinitesimal i) b ≠ 0 := fun h => part_at hd hb (congrFun h i)
  obtain ⟨p, hp'⟩ := HeckeTransferred.realized H.aligned H.identity hU hp
  let a : X.U.CAAt X.D U := ⟨p, HeckeTransferred.compatible H.aligned hC hp hp'⟩
  obtain ⟨ψ, hψ, _⟩ := H.pair_image hU a hp' hp
  have he : Reads Φ S i ψ := ⟨U, hU, b, a, hb, hp', hψ.2⟩
  exact ⟨ψ, he, fun _ h => unique H hd h he⟩

include H in
theorem part (hV : X.V ⊆ V) (a : X.U.CAAt X.D V) (ha : AdelicLevels.Realizes c a.val)
    (ν : CanonicalInfinitesimalCharacter F X.G T.smooth) (ψ : LinearParameters C n) :
    S.part (coeff Φ S d ψ) V ν c =
      if classOf a = Φ.c ψ then S.part d V ν c else 0 := by
  funext j
  by_cases hj : S.part d V ν c j ≠ 0
  · have h := identified H hV a ha hj ψ
    obtain ⟨_, hn, hc⟩ := HeckeConstituent.labels S hj
    by_cases he : classOf a = Φ.c ψ
    · simp [he, AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hn, hc,
        coeff, (h.mpr he.symm)]
    · have he' : ¬ Reads Φ S j ψ := fun h' => he (h.mp h').symm
      simp [he, AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, hn, hc, coeff, he']
  · have hz : S.part (coeff Φ S d ψ) V ν c j = 0 := by
      by_contra h
      obtain ⟨hd, hn, hc⟩ := HeckeConstituent.labels S h
      exact hj (by rw [← hn]; exact part_at (Set.indicator_apply_ne_zero.mp hd).2 hc)
    split <;> simp [hz, not_ne_iff.mp hj]

include H in
theorem supported (ψ : LinearParameters C n) (g : T.Test) :
    Function.support (fun ν => S.traceAt (coeff Φ S d ψ) ν g) ⊆
      {ν | N.imaginarySize ν = Φ.t ψ} := by
  intro ξ hm
  by_contra h
  apply hm
  trans ∑' _ : I, (0 : ℂ)
  swap
  · exact tsum_zero
  apply tsum_congr
  intro j
  by_cases hj : S.infinitesimalPart (coeff Φ S d ψ) ξ j = 0
  · rw [hj, zero_mul]
  obtain ⟨hn, hd⟩ := Set.indicator_apply_ne_zero.mp hj
  obtain ⟨hp, hj'⟩ := Set.indicator_apply_ne_zero.mp hd
  exact (h ((congrArg N.imaginarySize hn).symm.trans (size H hj' hp))).elim

omit [IsAffineHom X.G.X.hom] in
theorem finite (hf : S.FiniteAtTypes d) (ψ : LinearParameters C n) :
    S.FiniteAtTypes (coeff Φ S d ψ) := by
  intro ξ t
  apply (hf ξ t).subset
  intro j hj
  exact ⟨(Set.indicator_apply_ne_zero.mp hj.1).2, hj.2⟩

theorem fibre {J L : Type*} (q : J → L) (x : J →₀ ℂ) (b : L) :
    HasSum (fun j => if q j = b then x j else 0) (x.mapDomain q b) := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp [Finsupp.notMem_support_iff.mp hj]

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  {P : D.Twisted B} (Y : P.SpectralExpansion Φ N d O)

/-- At each permitted level, sum the selected pair traces over the shell.
The class projection retains every pair in the fibre. -/
theorem joint_sum (hV : X.V ⊆ V) (ψ : LinearParameters C n) (f : X.Level V) :
    HasSum (fun a : Shell N (Φ.t ψ) × K.Character V =>
      S.trace (S.part (coeff Φ S d ψ) V a.1.val a.2) (Y.e (includeLevel f)))
      (Φ.form id Y.W ψ (includeLevel f)) := by
  let U := HeckeTransferred.display Y.chart Y.inputs.aligned Y.inputs.identity V hV
  obtain ⟨Q, hQ, hR⟩ := Y.shell V U (Φ.t ψ)
  rw [Φ.form_apply, Finsupp.mapDomain_id, ← (Y.expansions.trace _ (Φ.t_nonneg ψ)).group V hV f,
    hR, ← Finsupp.mapDomain_comp]
  have hz (a : Shell N (Φ.t ψ) × K.Character V)
      (ha : a ∉ Set.range (intoShell N U (Φ.t ψ))) :
      S.trace (S.part (coeff Φ S d ψ) V a.1.val a.2) (Y.e (includeLevel f)) = 0 := by
    by_contra hn
    obtain ⟨j, hj, _⟩ := HeckeShellTypes.nonzero_part S _ _ _ _ _ hn
    obtain ⟨hd, he, hc⟩ := HeckeConstituent.labels S hj
    have h : S.part d V a.1.val a.2 j ≠ 0 := by
      rw [← he]
      exact part_at (Set.indicator_apply_ne_zero.mp hd).2 hc
    have hm := U.complete _ _ (fun e => h (congrFun e j))
    exact ha ⟨⟨(a.1.val, a.2), hm, a.1.property⟩, rfl⟩
  apply ((HeckeDisplayed.injective N U (Φ.t ψ)).hasSum_iff hz).mp
  refine (fibre (classOf ∘ family N U (Φ.t ψ)) (Q f) (Φ.c ψ)).congr_fun ?_
  intro a
  let b := pair N U (Φ.t ψ) a
  symm
  have hb : AdelicLevels.Realizes a.val.2 (family N U (Φ.t ψ) a).val := U.satake b
  simp only [Function.comp_apply, intoShell]
  rw [part Y.inputs hV _ hb a.val.1 ψ, hQ.value]
  by_cases he : classOf (family N U (Φ.t ψ) a) = Φ.c ψ
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he]
    simp [AdelicSpectrum.trace, AdelicSpectrum.traceAt, AdelicSpectrum.infinitesimalPart]

theorem trace_sum (hf : S.FiniteAtTypes d) (ψ : LinearParameters C n) (f : X.D.space) :
    HasSum (fun ξ => S.traceAt (coeff Φ S d ψ) ξ (Y.e f)) (Φ.form id Y.W ψ f) := by
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨V, hV, hv⟩ := (heckeLevels X.D X.U.K X.levels).2.1 b X.V
  let g : X.Level V := ⟨f.val, (hv V le_rfl).2 _ f.property hb⟩
  have hfix := HeckeConvolution.left_fixed Y.e Y.same Y.chart.level g
  apply (hasSum_subtype_iff_of_support_subset (supported Y.inputs ψ (Y.e f))).mp
  exact (joint_sum Y hV ψ g).prod_fiberwise fun ξ =>
    HeckeBiInvariant.sum_parts S _ adelicTestTypes (finite hf ψ)
      (Y.inputs.aligned.ramified.trans hV) ξ.val _ hfix

omit [IsAffineHom X.G.X.hom] in
theorem part_support {ψ : LinearParameters C n}
    (hi : S.part (coeff Φ S d ψ) V ν c i ≠ 0) : S.part d V ν c i ≠ 0 := by
  obtain ⟨hd, he, hc⟩ := HeckeConstituent.labels S hi
  rw [← he]
  exact part_at (Set.indicator_apply_ne_zero.mp hd).2 hc

include Y in
theorem semiFinite (hd : S.IsSemiFinite N d) (ψ : LinearParameters C n) :
    S.IsSemiFinite N (coeff Φ S d ψ) := by
  refine ⟨fun j hj => hd.hermitian j (Set.indicator_apply_ne_zero.mp hj).2, ?_, ?_, ?_,
    finite hd.finite_at_types ψ, ?_⟩
  · intro t
    obtain ⟨R, hr, hb⟩ := hd.real_bound t
    exact ⟨R, hr, fun j hj => hb j (Set.indicator_apply_ne_zero.mp hj).2⟩
  · intro W hw R hr t J hj
    apply (hd.finite_labels W hw R hr t J hj).subset
    rintro s ⟨hs, j, h, ht⟩
    exact ⟨hs, j, part_support h, ht⟩
  · intro W hw ξ b t
    apply (hd.finite_at_label W hw ξ b t).subset
    exact fun _ h => ⟨part_support h.1, h.2⟩
  · intro _ g _
    have hs := (trace_sum Y hd.finite_at_types ψ (Y.e.symm g)).summable
    rw [Y.e.apply_symm_apply] at hs
    exact hs.norm

include Y in
theorem row (ξ : CanonicalInfinitesimalCharacter F X.G T.smooth) (g : T.Test) (j : I) :
    HasSum (fun ψ => S.infinitesimalPart (coeff Φ S d ψ) ξ j * (S.rep j).character g)
      (S.infinitesimalPart d ξ j * (S.rep j).character g) := by
  by_cases hj : d j = 0
  · simp [AdelicSpectrum.infinitesimalPart, coeff, Set.indicator, hj, hasSum_zero]
  obtain ⟨ψ, hψ, huniq⟩ := exists_unique Y.inputs Y.chart hj (Y.forms j hj)
  refine (hasSum_ite_eq ψ _).congr_fun fun φ => ?_
  by_cases he : φ = ψ
  · subst φ
    by_cases hn : S.infinitesimal j = ξ <;>
      simp [AdelicSpectrum.infinitesimalPart, coeff, hn, hψ]
  · have hφ : ¬ Reads Φ S j φ := fun h => he (huniq φ h)
    by_cases hn : S.infinitesimal j = ξ <;>
      simp [AdelicSpectrum.infinitesimalPart, coeff, hn, he, hφ]

include Y in
theorem by_parameter (hf : S.FiniteAtTypes d)
    (ξ : CanonicalInfinitesimalCharacter F X.G T.smooth) (g : T.Test) :
    HasSum (fun ψ => S.traceAt (coeff Φ S d ψ) ξ g) (S.traceAt d ξ g) := by
  let s := (HeckeBiInvariant.finite_traceAt S d adelicTestTypes hf ξ g).toFinset
  have hz (j : I) (hj : j ∉ s) : S.infinitesimalPart d ξ j * (S.rep j).character g = 0 := by
    simpa only [s, Set.Finite.mem_toFinset, Function.mem_support, not_ne_iff] using hj
  rw [AdelicSpectrum.traceAt, tsum_eq_sum hz]
  refine (hasSum_sum (s := s) (fun j _ => row Y ξ g j)).congr_fun fun ψ => ?_
  apply tsum_eq_sum
  intro j hj
  by_cases he : S.infinitesimal j = ξ
  · by_cases hp : Reads Φ S j ψ
    · simpa [AdelicSpectrum.infinitesimalPart, he, coeff, hp] using hz j hj
    · simp [AdelicSpectrum.infinitesimalPart, he, coeff, hp]
  · simp [AdelicSpectrum.infinitesimalPart, he]

structure Result : Prop where
  parameter : ∀ j, d j ≠ 0 → ∃! ψ, Reads Φ S j ψ
  radius : ∀ j, d j ≠ 0 → ∀ ψ, Reads Φ S j ψ → N.imaginarySize (S.infinitesimal j) = Φ.t ψ
  labels : ∀ W, X.V ⊆ W → ∀ (b : K.Character W) (a : X.U.CAAt X.D W),
    AdelicLevels.Realizes b a.val → ∀ ξ ψ, S.part (coeff Φ S d ψ) W ξ b =
      if classOf a = Φ.c ψ then S.part d W ξ b else 0
  decomposition : ∀ ξ g, HasSum (fun ψ => S.traceAt (coeff Φ S d ψ) ξ g) (S.traceAt d ξ g)
  semi : ∀ ψ, S.IsSemiFinite N (coeff Φ S d ψ)
  pairs : ∀ W, X.V ⊆ W → ∀ ψ (f : X.Level W),
    HasSum (fun a : Shell N (Φ.t ψ) × K.Character W =>
      S.trace (S.part (coeff Φ S d ψ) W a.1.val a.2) (Y.e (includeLevel f)))
      (Φ.form id Y.W ψ (includeLevel f))
  value : ∀ ψ f, S.trace (coeff Φ S d ψ) (Y.e f) = Φ.form id Y.W ψ f

theorem result (hd : S.IsSemiFinite N d) : Result Y where
  parameter j hj := exists_unique Y.inputs Y.chart hj (Y.forms j hj)
  radius _ hj _ h := size Y.inputs hj h
  labels _ hV _ a ha := part Y.inputs hV a ha
  decomposition := by_parameter Y hd.finite_at_types
  semi := semiFinite Y hd
  pairs _ hW := joint_sum Y hW
  value ψ f := (trace_sum Y hd.finite_at_types ψ f).tsum_eq

end HeckeParameterSlice

open HeckeParameterSlice HeckeDiagram.Twisted.ComparisonData

/-- Identify the forms of the comparison by slicing the original
semi-finite virtual representation on its irreducible spectrum. -/
def HeckeParameterSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D},
    (∀ Y : P.SpectralExpansion Φ N d O, S.IsSemiFinite N d → Result Y) ∧
    ∀ (U : P.ComparisonData N d) (A₀ : U.Comparison), B.SpectralIdentity d →
      ParameterData Φ S N d O →
      ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y ∧ Result Y

end Langlands.Stabilization.Global
