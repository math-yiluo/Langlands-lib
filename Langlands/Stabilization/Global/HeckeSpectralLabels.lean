import Langlands.Stabilization.Global.HeckeFrobeniusBlocks
import Langlands.Stabilization.Global.HeckeParameterSlice
import Langlands.Stabilization.Global.HeckeVectorOccurrence
import Langlands.Stabilization.Global.HeckeRealizationProof
import Langlands.Stabilization.Global.HeckeConstituentProof
import Langlands.Stabilization.Global.HeckeBiInvariantProof
import Langlands.Stabilization.Global.HeckeConvolutionProof
import Langlands.Stabilization.Global.HeckeDisplayedProof
import Langlands.Stabilization.Global.HeckeShellTypesProof
import Langlands.Stabilization.Spectral.Theorem.SpectralStabilizationProof

/-! # The global block label from the spherical characters of a constituent -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeTransferred HeckeFrobeniusBlocks
open Spectral.AdelicTwist.Stability Spectral.Theorem HeckeDiagram.Twisted.ComparisonData
universe r u v w k q t z

namespace HeckeSpectralLabels
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {Φ : HeckeParameter X E C n} (S : AdelicSpectrum.{v,w} T K ram I)
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {N : AdelicSpectralNorms T}
  {d : I → ℂ} {O : AutomorphicModel X.D} {i : I}
  {V W : Finset (FinitePlace F)} {c : K.Character V} {b : K.Character W}

omit [IsAffineHom X.G.X.hom] in
/-- Compare the two actions on one nonzero fixed vector. The larger set
of excluded places gives a smaller compact subgroup. -/
theorem local_eq (hK : K.L = X.U.K) (h : V ⊆ W)
    (hc : (S.rep i).HasSphericalLabel K V c) (hb : (S.rep i).HasSphericalLabel K W b)
    {p : FinitePlace F} (hp : p ∉ W) (g : PlaceGroupPoints F X.G (.inr p)) :
    AdelicLevels.localValue c p g = AdelicLevels.localValue b p g := by
  obtain ⟨x, hx, hf⟩ := hc.1
  rw [hK] at hf
  obtain ⟨s, ht⟩ := exists_isDoubleCosetTransversal (X.U.K p).toSubgroup ⊤ (X.U.K p).toSubgroup
    (X.U.compact p) (X.U.K p).isOpen (by rw [top_inf_eq]) (Subgroup.mem_top g)
  exact smul_left_injective ℂ hx
    ((HeckeConstituent.local_sum hK hc (fun e => hp (h e)) ht x hf).symm.trans
      (HeckeConstituent.local_sum hK hb hp ht x (fun k hk => hf k (outside_antitone X.U.K h hk))))

omit [IsAffineHom X.G.X.hom] in
/-- The labels agree on the entire common good set, by comparison with
one character at the union of the two levels. -/
theorem overlap (hV : ram ⊆ V) {a : X.U.CAAt X.D V} {a' : X.U.CAAt X.D W}
    (hc : (S.rep i).HasSphericalLabel K V c) (ha : AdelicLevels.Realizes c a.val)
    (hb : (S.rep i).HasSphericalLabel K W b) (ha' : AdelicLevels.Realizes b a'.val)
    (p : FinitePlace F) (hv : p ∉ V) (hw : p ∉ W) : a.val.value p hv = a'.val.value p hw := by
  have h₁ : V ⊆ V ∪ W := Finset.subset_union_left
  have h₂ : W ⊆ V ∪ W := Finset.subset_union_right
  have hp : p ∉ V ∪ W := by simp [hv, hw]
  obtain ⟨x, hx, hf⟩ := hc.1
  obtain ⟨e, he⟩ := S.spherical i (V ∪ W) (hV.trans h₁)
    ⟨x, hx, fun k hk => hf k (outside_antitone K.L h₁ hk)⟩
  apply X.U.separates p (fun h => hv (a.val.good h))
  funext g
  rw [← ha.single p hv g, ← ha'.single p hw g, local_eq S ha.level h₁ hc he hp g,
    local_eq S ha'.level h₂ hb he hp g]

omit [IsAffineHom X.G.X.hom] in
theorem class_eq (hV : ram ⊆ V) {a : X.U.CAAt X.D V} {a' : X.U.CAAt X.D W}
    (hc : (S.rep i).HasSphericalLabel K V c) (ha : AdelicLevels.Realizes c a.val)
    (hb : (S.rep i).HasSphericalLabel K W b) (ha' : AdelicLevels.Realizes b a'.val) :
    classOf a = classOf a' := by
  apply Subtype.ext
  exact Quotient.sound (Eventually.of_forall (overlap S hV hc ha hb ha'))

/-- The GL input on the spectral subset. A block description is needed
only at pairs with nonzero coefficient vector. The uniqueness condition
concerns the fibres over parameters and can also hold for an empty fibre. -/
structure Labels (Φ : HeckeParameter X E C n) (d : I → ℂ) (O : AutomorphicModel X.D) : Prop where
  fits : ∀ V, X.V ⊆ V → ∀ (c : K.Character V) (a : X.U.CAAt X.D V),
    AdelicLevels.Realizes c a.val → a.val ∈ X.U.CAutAt O V →
    ∀ ν, S.part d V ν c ≠ 0 → ∃ s, Φ.Fits a s
  unique : HeckeSpectralImage.LevelUnique Φ O

variable {S}

omit [IsAffineHom X.G.X.hom] in
/-- The all-level isobaric description is one sufficient criterion. -/
theorem Labels.of_levels (hu : OnLevels Φ O) (hr : Φ.Rigid)
    (hm : ∀ p (h : p ∉ X.U.bad), Nonempty (Cycles Φ h)) : Labels S Φ d O where
  fits V _ _ a _ ha _ _ := by
    obtain ⟨s, ds, hs⟩ := hu V a ha
    exact ⟨s, ds, Eventually.of_forall hs⟩
  unique := by
    intro ψ V _ a ha b hb
    exact hu.equal hr hm ha.1 hb.1 (ha.2.trans hb.2.symm)

omit [IsAffineHom X.G.X.hom] in
/-- Alternatively, the parametrization need only cover the contributing
classes, together with the fixed-level uniqueness on the image. -/
theorem Labels.of_image (hu : HeckeSpectralImage.LevelUnique Φ O)
    (he : ∀ V, X.V ⊆ V → ∀ (c : K.Character V) (a : X.U.CAAt X.D V),
      AdelicLevels.Realizes c a.val → a.val ∈ X.U.CAutAt O V →
      ∀ ν, S.part d V ν c ≠ 0 → ∃ ψ, Φ.c ψ = classOf a) : Labels S Φ d O where
  fits V hv c a ha ho ν hn := by
    obtain ⟨ψ, hψ⟩ := he V hv c a ha ho ν hn
    exact ⟨_, (Φ.fits_family ψ).congr hψ⟩
  unique := hu

/-- The GL description on each level gives one common block sum for a
constituent. The occurrence argument uses the coefficient vector itself. -/
theorem isobaric (H : Alignment X B d) (hp : B.SpectralIdentity d)
    (ho : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)) (hu : Labels S Φ d O) :
    HeckeSpectralImage.Isobaric Φ S d := by
  intro i hi
  by_cases h : ∃ V, X.V ⊆ V ∧ ∃ (c : K.Character V) (a : X.U.CAAt X.D V),
      (S.rep i).HasSphericalLabel K V c ∧ AdelicLevels.Realizes c a.val
  · obtain ⟨V, hV, c, a, hc, ha⟩ := h
    have hn : S.part d V (S.infinitesimal i) c ≠ 0 := fun h =>
      HeckeParameterSlice.part_at hi hc (congrFun h i)
    have hr := H.ramified.trans hV
    have ht := HeckeSupported.part_twisted H hp hV ha hn
    have hm := HeckeVectorOccurrence.automorphic S ho hr ha hn
    obtain ⟨s, hf⟩ := hu.fits V hV c a ha ⟨a.property, hm, ht⟩ _ hn
    exact ⟨s, fun W _ b a' hb ha' => hf.congr (class_eq S hr hc ha hb ha')⟩
  · exact ⟨0, fun V hV c a hc ha => (h ⟨V, hV, c, a, hc, ha⟩).elim⟩

/-- The GL and archimedean hypotheses for a parameter expansion, expressed
using the local formula on automorphic families. -/
structure Data (Φ : HeckeParameter X E C n) (S : AdelicSpectrum.{v,w} T K ram I)
    (N : AdelicSpectralNorms T) (d : I → ℂ) (O : AutomorphicModel X.D) : Prop where
  forms : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)
  cycles : ∀ᶠ p in cofinite, ∀ h : p ∉ X.U.bad, Nonempty (Cycles Φ h)
  labels : Labels S Φ d O
  twist : TwistFormula Φ
  rigid : Φ.Rigid
  weights : HeckeSupported.Weights Φ N S d

theorem Data.parameters (h : Data Φ S N d O) (H : Alignment X B d) (hp : B.SpectralIdentity d) :
    ParameterData Φ S N d O :=
  ⟨isobaric H hp h.forms h.labels, h.rigid, h.twist.duality,
    HeckeFrobeniusBlocks.separates h.cycles, h.weights, h.forms⟩

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  {P : D.Twisted B} (U : P.ComparisonData N d)

/-- One choice of the expansion serves the comparison, the single-family
formula at every level, and the trace on the parameter subfamily. -/
def Result (A₀ : U.Comparison) (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D) : Prop :=
  ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y ∧
    Φ.Single O Y.U Y.W ∧ HeckeParameterSlice.Result Y

theorem laws : HeckeRealization.Laws.{v,w} :=
  ⟨heckeDisplayed, heckeBiInvariant, heckeShellTypes, heckeConvolution, adelicTestTypes⟩

theorem Data.result (h : Data Φ S N d O) (hp : B.SpectralIdentity d) (A₀ : U.Comparison) :
    Result U A₀ Φ O := by
  obtain ⟨Y, hy⟩ := U.at_parameters heckeConstituent heckeRealization laws hp A₀
    (h.parameters U.aligned hp)
  exact ⟨Y, hy, hy.single h.labels.unique, HeckeParameterSlice.result Y U.realizes.1⟩

end HeckeSpectralLabels

/-- Specialize the MW formula on the actual coefficients using the GL
description on automorphic families and the local block coordinates. -/
def HeckeSpectralLabelsStatement : Prop :=
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d), W.Induction →
    Formula.Separation.{v,w,v,w,0,q,t,z} W N →
    U.Conclusion ∧ ∀ (A₀ : U.Comparison)
      {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
      (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D),
      HeckeSpectralLabels.Data Φ S N d O → HeckeSpectralLabels.Result U A₀ Φ O

end Langlands.Stabilization.Global
