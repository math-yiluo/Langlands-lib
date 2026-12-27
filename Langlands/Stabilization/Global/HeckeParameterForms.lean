import Langlands.Stabilization.Global.HeckeOffImage

/-! # The discrete trace and the stable form at a parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral
open Spectral.AdelicTwist.Stability
universe r u v w z i p b m y
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F}
  {Φ : HeckeParameter X E C n}

namespace HeckeSystem.SimpleFamily
variable {Idx : Type} {W : Type} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {B : HeckeSystem X Idx}
  {C' : ℝ → B.Classes} (J : B.SimpleFamily Φ C' L a) (ψ : LinearParameters C n)
  (ht : J.Traceable (Φ.t ψ) (Φ.c ψ))

/-- The linear form on the full Hecke space given by the ordinary
compression to the isotypic parts of the parameter. -/
def traceForm (j : J.simple) : (B.Y j.val).D.space →ₗ[ℂ] ℂ :=
  ((J.stage j).D.existsUnique_isTrace (B.M j.val).T.transfer.val (Φ.t ψ) (Φ.c ψ) (ht j)).exists.choose

theorem isTrace (j : J.simple) :
    (J.stage j).D.IsTrace (B.M j.val).T.transfer.val (Φ.t ψ) (Φ.c ψ) (J.traceForm ψ ht j) :=
  ((J.stage j).D.existsUnique_isTrace (B.M j.val).T.transfer.val (Φ.t ψ) (Φ.c ψ) (ht j)).exists.choose_spec

theorem character_sum (j : J.simple) (f : (B.Y j.val).D.space) :
    HasSum (fun l : (J.stage j).selected ψ => ((J.stage j).D.mult l.val : ℂ) *
      (J.stage j).D.character l.val f) (J.traceForm ψ ht j f) := by
  have hsum := ((heckeMultiplicity (J.stage j).D (B.M j.val).T.transfer.val (Φ.t ψ) (Φ.c ψ)).2.1 f
    (ht j f)).2
  exact (((J.isTrace ψ ht j) f).2.symm ▸ hsum)

theorem traced_eq (j : J.simple) (Y : J.system.Fam) :
    J.traced (Φ.t ψ) (Φ.c ψ) j.val Y = B.iota j.val *
      J.traceForm ψ ht j (B.representatives J.datum J.ell J.σ Y j.val) := by
  rw [traced, dite_eq_left j.property]
  exact congrArg (B.iota j.val * ·) ((J.isTrace ψ ht j _).2.symm)

/-- The part of the stable term left after removing the discrete trace
on simple groups. On a product keep the entire stable term. -/
def correction (j : Idx) : (B.Y j).D.space →ₗ[ℂ] ℂ :=
  Φ.form (B.M j).T.transfer.val (fun t => C' t j) ψ -
    if hj : j ∈ J.simple then J.traceForm ψ ht ⟨j, hj⟩ else 0

theorem correction_product (j : Idx) (hj : j ∉ J.simple) :
    J.correction ψ ht j = Φ.form (B.M j).T.transfer.val (fun t => C' t j) ψ := by
  rw [correction, dite_eq_right hj, sub_zero]

theorem correction_simple (j : J.simple) (f : (B.Y j.val).D.space) :
    J.correction ψ ht j.val f =
      Φ.form (B.M j.val).T.transfer.val (fun t => C' t j.val) ψ f - J.traceForm ψ ht j f := by
  rw [correction, dite_eq_left j.property, LinearMap.sub_apply]

def corrections (Y : J.system.Fam) : ℂ :=
  ∑ j ∈ B.support J.datum J.ell J.σ Y, B.iota j * J.correction ψ ht j
    (B.representatives J.datum J.ell J.σ Y j)

/-- The comparison on a full compatible family with an arbitrary common
source, separating the weighted discrete traces. -/
def Balance (A : ℝ → X.U.ClassParts X.D) : Prop :=
  ∀ (f : X.D.space) (Y : J.system.Fam), J.system.Matches f Y.val →
    HasSum (fun j => J.traced (Φ.t ψ) (Φ.c ψ) j Y)
      (Φ.form id A ψ f - J.corrections ψ ht Y)

theorem balance (A : ℝ → X.U.ClassParts X.D)
    (hf : B.FamilyIdentity J.datum J.ell J.σ id (A (Φ.t ψ)) (C' (Φ.t ψ))) :
    J.Balance ψ ht A := by
  intro f Y hm
  have hc := DFunLike.congr_fun (hf f Y hm) (Φ.c ψ)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hc
  have he : Φ.form id A ψ f - J.corrections ψ ht Y =
      ∑ j ∈ B.support J.datum J.ell J.σ Y, J.traced (Φ.t ψ) (Φ.c ψ) j Y := by
    change Finsupp.mapDomain id (A (Φ.t ψ) f) (Φ.c ψ) - _ = _
    rw [hc, corrections, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let g := B.representatives J.datum J.ell J.σ Y j
    change B.iota j * Φ.form (B.M j).T.transfer.val (fun t => C' t j) ψ g -
        B.iota j * J.correction ψ ht j g = _
    rw [correction, LinearMap.sub_apply, ← mul_sub, sub_sub_cancel]
    by_cases hj : j ∈ J.simple
    · rw [dite_eq_left hj]
      exact (J.traced_eq ψ ht ⟨j,hj⟩ Y).symm
    · rw [dite_eq_right hj, LinearMap.zero_apply, mul_zero, traced, dite_eq_right hj]
  rw [he]
  exact J.sum_traced _ _ ht Y

/-- The character implication at a parameter, without assuming any
vanishing of the ambient or simple terms at that parameter. -/
def CharacterComparison : Prop :=
  let t := Φ.t ψ
  let c := Φ.c ψ
  Nonempty (J.Models t c) ∧
  ∀ M : J.Models t c, let A := J.expansion t c M
    (∀ j : J.simple, ∀ Y, A.piece j.val Y = B.iota j.val *
      J.traceForm ψ ht j (B.representatives J.datum J.ell J.σ Y j.val)) ∧
    (∀ j, j ∉ J.simple → ∀ Y, A.piece j Y = 0) ∧
    (∀ l, 0 < A.c l) ∧ A.Bounded ∧
    (FamilySystem.PositiveExpansion.Localizes.{0,0,0,0,0,i,p,b,m,y} A →
      A.Isolates ∧ ((∀ Y, ∑' j, A.piece j Y = 0) →
        ∀ j : J.simple, (J.stage j).selected ψ = ∅ ∧ J.traceForm ψ ht j = 0))

theorem character_comparison (D : J.Frames) :
    CharacterComparison.{z,i,p,b,m,y} J ψ ht := by
  have h := heckeWeights heckeMultiplicity leadingOrbitSums heckePositive J (Φ.t ψ) (Φ.c ψ) ht
  refine ⟨h.1, fun M => ?_⟩
  have ha := h.2 M
  have hb := ha.2.1 (D.bounded _ _)
  have hf := D.resolutions.finiteMultiplicity (Φ.t ψ) (Φ.c ψ)
  refine ⟨fun j Y => (ha.1 j.val Y).trans (J.traced_eq ψ ht j Y), ?_, ha.2.2.1 hf, hb, ?_⟩
  · intro j hj Y
    rw [ha.1 j Y, traced, dite_eq_right hj]
  · intro hm
    have hi := ((heckeProductBlocks product_laws _ hb).2 hm).1
    refine ⟨hi, fun hv j => ?_⟩
    have e := ha.2.2.2 (D.bounded _ _) hf hi
      (fun Y => (tsum_congr fun j => (ha.1 j Y).symm).trans (hv Y)) j
    exact ⟨e.1, LinearMap.ext fun f => (J.isTrace ψ ht j f).2.trans (e.2 f)⟩

end HeckeSystem.SimpleFamily

namespace HeckeDiagram.Twisted.SpectralExpansion
variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
  {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
  (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
  (Q : Z.Spectra Φ R) (h : D.Inputs)

include Q in
theorem traceable (t : ℝ) (c : X.U.CA X.D) : (Z.family Φ h Y.W').Traceable t c := by
  intro j f
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let m := Q.model j
  let q := (P.M j.val).T.transfer.val
  obtain ⟨L, hl, _⟩ := m.discrete.existsUnique_isTrace q t c (m.traceClass q t c)
  exact (((m.isTrace_iff q t c L).mp hl) f).1

variable (hr : HeckeRealizationStatement.{v,w}) (hl : HeckeRealization.Laws.{v,w})
  (ψ : LinearParameters C n) (j : Z.simple)

include hr hl in
/-- The same compression trace for the original selection and the
joint display of the invariant trace. -/
theorem compare (V : Finset (FinitePlace F)) (hv : (P.system.Y j.val).V ⊆ V) :
    let J := Z.family Φ h Y.W'
    let G := J.stage j
    let M := J.traceForm ψ (Y.traceable Q h _ _) j
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    a.H.Comparison.{0,0,0,0} (a.discrete.level V hv) G.T.transfer.val (Φ.t ψ) (Φ.c ψ)
      (G.invariant (Φ.t ψ)) (fun f => M (includeLevel f)) := by
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let a := Q.model j
  let _ := a.height
  let J := Z.family Φ h Y.W'
  let G := J.stage j
  let q := G.T.transfer.val
  let M := J.traceForm ψ (Y.traceable Q h _ _) j
  let t := Φ.t ψ
  let c := Φ.c ψ
  let U := Z.properSystem Φ R h j t (Φ.t_nonneg ψ) (Q.products j t (Φ.t_nonneg ψ)) Y.expansions
  have hs := a.radius _ hr hl (Q.reads j) V hv t (Φ.t_nonneg ψ)
  obtain ⟨M', ⟨hm, _, he⟩, _⟩ := (@heckeSplit.{0,0,0,0} fixedRadius heckeJoint heckeOrdinary
    heckeLevels heckeDiscrete F _ _ G.X _ _ a.M.A _ _ _ _ _ a.M.κ a.H _ a.M.classes
    V (a.discrete.level V hv) t U.I U.U (G.invariant t)
    hs U.trace U.classes _ q c).2 a.ordinary a.discrete rfl ((a.partition.2 q).cover t c)
      (a.traceClass q t c)
  have hm' : a.discrete.IsTrace q t c M := (a.isTrace_iff q t c M).mpr
    (J.isTrace ψ (Y.traceable Q h t c) j)
  have eq : M' = M := (a.discrete.existsUnique_isTrace q t c (a.traceClass q t c)).unique hm hm'
  rw [eq] at he
  exact he

/-- At each admissible level retain both the proper Levi sum and the
proper endoscopic sum. No vanishing at a parameter is built in. -/
def AtParameter : Prop :=
  let J := Z.family Φ h Y.W'
  let G := J.stage j
  let M := J.traceForm ψ (Y.traceable Q h _ _) j
  let t := Φ.t ψ
  let c := Φ.c ψ
  let ht := Φ.t_nonneg ψ
  let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let a := Q.model j
  G.D.IsTrace G.T.transfer.val t c M ∧ G.D.AtLevels G.T.transfer.val t c M ∧
    (∀ f, HasSum (fun l : G.selected ψ => (G.D.mult l.val : ℂ) * G.D.character l.val f) (M f)) ∧
    G.X.Stable (Φ.form G.T.transfer.val G.stable ψ) ∧
    ∀ V (hv : G.X.V ⊆ V), let K₀ := a.discrete.level V hv
      let T₀ := K₀.fibre (G.T.transfer.val ∘ classOf) t c
      ∀ f : G.X.Level V,
        Φ.form G.T.transfer.val G.invariant ψ (includeLevel f) =
          M (includeLevel f) + a.H.remainder K₀ T₀ f ∧
        ∀ g : U.B.Tests, U.B.Matching V f g →
          M (includeLevel f) + a.H.remainder K₀ T₀ f =
          Φ.form G.T.transfer.val G.stable ψ (includeLevel f) +
            ∑ e ∈ U.B.active V, U.B.iota e *
              (U.B.Y e).component (G.T.transfer.val ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e) ∧
          J.correction ψ (Y.traceable Q h _ _) j.val (includeLevel f) =
            a.H.remainder K₀ T₀ f -
            ∑ e ∈ U.B.active V, U.B.iota e *
              (U.B.Y e).component (G.T.transfer.val ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e)

include hr hl in
theorem at_parameter : Y.AtParameter Q h ψ j := by
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  let a := Q.model j
  let J := Z.family Φ h Y.W'
  let G := J.stage j
  let q := G.T.transfer.val
  let t := Φ.t ψ
  let c := Φ.c ψ
  let ht := Φ.t_nonneg ψ
  let M := J.traceForm ψ (Y.traceable Q h t c) j
  let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
  have hp := ((Z.ordinary j).partition_of_spherical heckePartition a.spherical).2 q
  have hm := J.isTrace ψ (Y.traceable Q h t c) j
  have hlev := ((heckeDiscrete heckeLevels G.X G.D q t c (hp.cover t c)
    (fun f => (hm f).1)).2 M).mp hm
  have hd := G.difference_of_classes R ψ U
    ((Z.proper_comparison Φ R h Y.expansions j t ht (Q.products j t ht)).2 q)
  refine ⟨hm, hlev, J.character_sum ψ (Y.traceable Q h t c) j, Y.comparison.stable ψ j.val, ?_⟩
  intro V hv K₀ T₀ f
  have eq := (Y.compare Q h hr hl ψ j V hv f).2.2.2.2.2.1
  refine ⟨eq, fun g hg => ?_⟩
  have e := eq.symm.trans (sub_eq_iff_eq_add'.mp (hd V hv f g hg))
  refine ⟨e, ?_⟩
  exact (J.correction_simple ψ (Y.traceable Q h t c) j (includeLevel f)).trans
    (sub_eq_sub_iff_add_eq_add.mpr (e.symm.trans (add_comm _ _)))

end HeckeDiagram.Twisted.SpectralExpansion

/-- Parameter comparison on the original discrete fibres, before any
hypothesis of support, exhaustion or vanishing at this parameter. -/
def HeckeParameterFormsStatement : Prop :=
  HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{z}} {n : ℕ}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Φ : HeckeParameter X E C n) (Y : P.SpectralExpansion Φ N d O)
    (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R) (h : D.Inputs)
    (ψ : LinearParameters C n),
    let J := Z.family Φ h Y.W'
    let ht := Y.traceable Q h (Φ.t ψ) (Φ.c ψ)
    (∀ j : Z.simple, Y.AtParameter Q h ψ j) ∧
    (∀ j, j ∉ Z.simple → J.correction ψ ht j =
      Φ.form (P.M j).T.transfer.val (fun t => Y.W' t j) ψ) ∧
    J.Balance ψ ht Y.W ∧
    (J.Frames → HeckeSystem.SimpleFamily.CharacterComparison.{z,i,p,b,m,y} J ψ ht)

end Langlands.Stabilization.Global
