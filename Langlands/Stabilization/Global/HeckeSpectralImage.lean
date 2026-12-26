import Langlands.Stabilization.Global.HeckeSupported
import Langlands.Stabilization.Global.HeckeParameterSplit
import Langlands.Stabilization.Global.HeckeBlocksProof

/-! # The parameter image of the contributing general linear spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeOrigin HeckeTransferred
open Spectral.AdelicTwist.Stability
universe u v w
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {A : CuspidalData.{u}} {n : ℕ} {X : HeckeStage F}
  (Φ : HeckeParameter X E A n) {V W : Finset (FinitePlace F)}

namespace HeckeParameter

/-- A finite-place description by a sum of general linear blocks, with
no duality condition on the sum. -/
def Fits (a : X.U.CAAt X.D V) (s : FormalSum A.Class) : Prop :=
  GlobalGL.degree s = n ∧ ∀ᶠ v in cofinite, ∀ hv : v ∉ V, ∀ w : FinitePlacesAbove E v,
    (∀ b ∈ s, b.label ∈ Φ.unramified w.val b.m) ∧
    ∀ x : FrobeniusLift (X.U.L v).toMatrixLGroup, Quotient.mk _ x = a.val.value v hv →
      let j := Φ.std.index v (fun h => hv (a.val.good h)) w
      Matrix.charpoly ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) = Φ.poly s w.val

/-- Uniqueness of the block description at almost all finite places. -/
def Rigid : Prop :=
  ∀ V (a : X.U.CAAt X.D V) s r, Φ.Fits a s → Φ.Fits a r → s = r

/-- Compatibility of the twisting operation with the duality on general
linear blocks, restricted to twisted families. -/
def Duality : Prop :=
  ∀ V (a : X.U.CAAt X.D V) s, a.val.Twisted → Φ.Fits a s → Φ.Fits a (dual A s)

theorem fits_family (ψ : LinearParameters A n) : Φ.Fits (Φ.family ψ) ψ.val.val :=
  ⟨ψ.val.property, Eventually.of_forall fun v hv w => ⟨Φ.good ψ v hv w, Φ.satake ψ v hv w⟩⟩

variable {Φ}

theorem Fits.congr {a : X.U.CAAt X.D V} {b : X.U.CAAt X.D W} {s : FormalSum A.Class}
    (hs : Φ.Fits a s) (he : classOf a = classOf b) : Φ.Fits b s := by
  have h : a.val.toClass = b.val.toClass := congrArg Subtype.val he
  have eq : ∀ᶠ v in cofinite, ∀ ha : v ∉ V, ∀ hb : v ∉ W,
      a.val.value v ha = b.val.value v hb := Quotient.exact h
  refine ⟨hs.1, ?_⟩
  have ho : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
  filter_upwards [hs.2, eq, ho] with v hv heq ha hb w
  exact ⟨(hv ha w).1, fun x hx => (hv ha w).2 x (hx.trans (heq ha hb).symm)⟩

theorem Rigid.injective (h : Φ.Rigid) : Function.Injective Φ.c := by
  intro ψ φ he
  exact Subtype.ext (Subtype.ext (h _ (Φ.family φ) _ _
    ((Φ.fits_family ψ).congr he) (Φ.fits_family φ)))

theorem Rigid.separatesBlocks (h : Φ.Rigid) : Φ.SeparatesBlocks := by
  intro ψ b hd hp
  have hf : Φ.Fits (Φ.family ψ) {b} := by
    refine ⟨by simpa [GlobalGL.degree] using hd, ?_⟩
    filter_upwards [hp] with v hv ho w
    refine ⟨by simpa using (hv w).1, fun x hx => ?_⟩
    refine (Φ.satake ψ v ho w x hx).trans ((hv w).2.2.symm.trans ?_)
    simp [poly, blockPolynomial]
  rw [h _ _ _ _ (Φ.fits_family ψ) hf]
  simp [isobaricShifts]

theorem Fits.image {a : X.U.CAAt X.D V} {s : FormalSum A.Class} (hs : Φ.Fits a s)
    (hr : Φ.Rigid) (hd : Φ.Duality) (hp : Φ.Separates) (ht : a.val.Twisted) :
    ∃! ψ, Φ.c ψ = classOf a := by
  let ψ : LinearParameters A n := ⟨⟨s, hs.1⟩, hr _ a _ _ (hd _ a s ht hs) hs⟩
  have h := (heckeBlocks Φ hp (Φ.t ψ) (Φ.c ψ)).1 ψ
  have hread := (h.mpr ⟨rfl, rfl⟩).1
  have he : Φ.c ψ = classOf a := by
    have h' : Φ.Reads (Φ.t ψ) (classOf a) (Φ.arch ψ.val.val) (Φ.poly ψ.val.val) :=
      ⟨hread, V, a, rfl, hs.2.mono fun _ hv ho w => (hv ho w).2⟩
    exact (((heckeBlocks Φ hp (Φ.t ψ) (classOf a)).1 ψ).mp h').2
  exact ⟨ψ, he, fun φ hφ => hr.injective (hφ.trans he.symm)⟩

end HeckeParameter

namespace HeckeSpectralImage
open HeckeDisplayed HeckeRealization HeckeSupported
variable [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {d : I → ℂ}

/-- One block sum per contributing constituent, before passing to the
self-dual subset and independently of the infinitesimal character. -/
def Isobaric (S : AdelicSpectrum.{v,w} T K ram I) (d : I → ℂ) : Prop :=
  ∀ i, d i ≠ 0 → ∃ s, ∀ V, X.V ⊆ V → ∀ (c : K.Character V) (a : X.U.CAAt X.D V),
    (S.rep i).HasSphericalLabel K V c → AdelicLevels.Realizes c a.val → Φ.Fits a s

structure Inputs (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (N : AdelicSpectralNorms T)
    (d : I → ℂ) : Prop where
  aligned : Alignment X B d
  identity : B.SpectralIdentity d
  blocks : Isobaric Φ S d
  rigid : Φ.Rigid
  duality : Φ.Duality
  separates : Φ.Separates
  weights : Weights Φ N S d

namespace Inputs
variable {Φ} {N : AdelicSpectralNorms T} (H : Inputs Φ B N d)

include H in
theorem pair_image {ν : CanonicalInfinitesimalCharacter F X.G T.smooth} {c : K.Character V}
    (hV : X.V ⊆ V) (a : X.U.CAAt X.D V) (ha : AdelicLevels.Realizes c a.val)
    (hp : S.part d V ν c ≠ 0) :
    ∃! ψ, Φ.t ψ = N.imaginarySize ν ∧ Φ.c ψ = classOf a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  obtain ⟨hd, he, hc⟩ := HeckeConstituent.labels S (show S.part d V ν c i ≠ 0 from hi)
  obtain ⟨s, hs⟩ := H.blocks i hd
  have ht := part_twisted H.aligned H.identity hV ha hp
  obtain ⟨ψ, hψ, hu⟩ := (hs V hV c a hc ha).image H.rigid H.duality H.separates ht
  obtain ⟨_, hw⟩ := H.weights
  have hw' := hw i hd
  rw [he] at hw'
  exact ⟨ψ, ⟨(hw'.1 _ (hw'.2 V hV c a hc ha ψ hψ)).symm, hψ⟩, fun φ hφ => hu φ hφ.2⟩

variable (O : AutomorphicModel X.D) (hc : HeckeConstituentStatement.{v,w})
  (hO : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i))
  (e : X.D.space → T.Test) (he : ∀ f, (e f).val = f.val) (hk : K.L = X.U.K)

include H hc hO he hk in
theorem at_level {t : ℝ} {L : X.D.space →ₗ[ℂ] ℂ} (U : Display (X := X) S d V)
    {Q} (hQ : AtShell e N U t L Q) (f : X.Level V) (a : X.U.CAAt X.D V)
    (ha : a ∈ ((Q f).mapDomain (family N U t)).support) :
    a.val ∈ X.U.CAutAt O V ∧ ∃! ψ, Φ.t ψ = t ∧ Φ.c ψ = classOf a := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have hn := Finsupp.mem_support_iff.mp hb
  rw [hQ.value] at hn
  have hp : S.part d V b.val.1 b.val.2 ≠ 0 := by
    obtain ⟨i, hi, _⟩ := HeckeShellTypes.nonzero_part S d V _ _ _ hn
    exact fun hz => hi (congrFun hz i)
  have hs := U.satake (pair N U t b)
  have hau := (hc (X := X) S d O hO V U.contains _ _ _ _ hs
    (HeckeConvolution.left_fixed e he hk f) hn).1
  have hi := H.pair_image U.good (family N U t b) hs hp
  rw [b.property.2] at hi
  exact ⟨⟨(family N U t b).property, hau, part_twisted H.aligned H.identity U.good hs hp⟩, hi⟩

include H hc hO he hk in
theorem support {t : ℝ} {L : X.D.space →ₗ[ℂ] ℂ} {R : X.U.LevelParts X.D}
    {C : X.U.ClassParts X.D} (hg : Expands X.V L R C)
    (hR : ∀ V, X.V ⊆ V → ∃ U : Display (X := X) S d V, ∃ Q, AtShell e N U t L Q ∧
      ∀ f, R V f = (Q f).mapDomain (family N U t)) : Support Φ O R C t := by
  have level : ∀ V, X.V ⊆ V → ∀ f : X.Level V, ∀ a ∈ (R V f).support,
      a.val ∈ X.U.CAutAt O V ∧ ∃! ψ, Φ.t ψ = t ∧ Φ.c ψ = classOf a := by
    intro V hV f a ha
    obtain ⟨U, Q, hQ, eq⟩ := hR V hV
    rw [eq] at ha
    exact H.at_level O hc hO e he hk U hQ f a ha
  have glob : ∀ f : X.D.space, ∀ c ∈ (C f).support, ∃! ψ, Φ.t ψ = t ∧ Φ.c ψ = c := by
    intro f c hmem
    obtain ⟨b, hb⟩ := f.property.2.2.2
    obtain ⟨V, hV, hv⟩ := (heckeLevels X.D X.U.K X.levels).2.1 b X.V
    let g : X.Level V := ⟨f.val, (hv V le_rfl).2 _ f.property hb⟩
    have eq : C f = (R V g).mapDomain classOf := (hg.group V hV g).symm
    rw [eq] at hmem
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    exact (level V hV g a ha).2
  refine ⟨fun V hv f a ha => (level V hv f a ha).1, fun V hv f a ha => (level V hv f a ha).2,
    glob, fun c hn => ?_⟩
  ext f
  simp only [HeckeStage.component, HeckeStage.regroup, LinearMap.comp_apply,
    Finsupp.lapply_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id, LinearMap.zero_apply]
  exact Finsupp.notMem_support_iff.mp fun ha => hn (glob f c ha).exists

end Inputs

/-- Uniqueness at a given level is only required over the parameter image. -/
def LevelUnique (O : AutomorphicModel X.D) : Prop :=
  ∀ ψ V, X.V ⊆ V → {a : X.U.CAAt X.D V | a.val ∈ X.U.CAutAt O V ∧ classOf a = Φ.c ψ}.Subsingleton

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
theorem single (O : AutomorphicModel X.D) (hr : Φ.Rigid) (hu : LevelUnique Φ O)
    {L : ℝ → X.D.space →ₗ[ℂ] ℂ} {R : ℝ → X.U.LevelParts X.D} {C : ℝ → X.U.ClassParts X.D}
    (hg : ∀ t, 0 ≤ t → Expands X.V (L t) (R t) (C t))
    (hs : ∀ t, 0 ≤ t → Support Φ O (R t) (C t) t) : Φ.Single O R C := by
  refine ⟨fun t ht f c hc => ?_, fun ψ V hv => ?_⟩
  · obtain ⟨ψ, hψ, _⟩ := (hs t ht).2.2.1 f c hc
    exact ⟨ψ, hψ.2, fun φ hφ => hr.injective (hφ.trans hψ.2.symm)⟩
  · intro D
    have ht := Φ.t_nonneg ψ
    have hm := (hs _ ht).1 V hv
    refine ⟨hu ψ V hv, fun f => ⟨?_, ?_⟩⟩
    · intro a ha
      rw [Φ.form_apply, Finsupp.mapDomain_id, ← (hg _ ht).group V hv f,
        Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single a]
      · rw [Finsupp.single_apply, ite_eq_left ha.2]
      · intro b hb hne
        rw [Finsupp.single_apply, ite_eq_right (fun he => hne (hu ψ V hv ⟨hm f b hb, he⟩ ha))]
      · intro h
        rw [Finsupp.notMem_support_iff.mp h, Finsupp.single_zero, Finsupp.zero_apply]
    · intro hD
      rw [Φ.form_apply, Finsupp.mapDomain_id, ← (hg _ ht).group V hv f]
      apply Finsupp.mapDomain_of_notMem_image_support
      rintro ⟨a, ha, he⟩
      have h : a ∈ D := ⟨hm f a ha, he⟩
      exact Set.notMem_empty a (hD ▸ h)

end HeckeSpectralImage

open HeckeSpectralImage HeckeDisplayed HeckeRealization

/-- The isobaric image input concerns the constituents of nonzero
coefficient. Uniqueness of automorphic representatives at a fixed level
is needed only for the last assertion. -/
def HeckeSpectralImageStatement : Prop :=
  HeckeConstituentStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {A : CuspidalData.{u}} {n : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} (Φ : HeckeParameter X E A n)
    (N : AdelicSpectralNorms T) (d : I → ℂ), Inputs Φ B N d →
    Function.Injective Φ.c ∧ Φ.SeparatesBlocks ∧
    (∀ V, X.V ⊆ V → ∀ ν (c : K.Character V) (a : X.U.CAAt X.D V), AdelicLevels.Realizes c a.val →
      S.part d V ν c ≠ 0 → ∃! ψ, Φ.t ψ = N.imaginarySize ν ∧ Φ.c ψ = classOf a) ∧
    ∀ O : AutomorphicModel X.D, (∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)) →
    ∀ e : X.D.space → T.Test, (∀ f, (e f).val = f.val) → K.L = X.U.K →
    ∀ (L : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D) (C : ℝ → X.U.ClassParts X.D),
    (∀ t, 0 ≤ t → Expands X.V (L t) (R t) (C t)) →
    (∀ t, 0 ≤ t → ∀ V, X.V ⊆ V → ∃ U : Display (X := X) S d V, ∃ Q,
      AtShell e N U t (L t) Q ∧ ∀ f, R t V f = (Q f).mapDomain (family N U t)) →
    (∀ t, 0 ≤ t → HeckeSupported.Support Φ O (R t) (C t) t) ∧
    (LevelUnique Φ O → Φ.Single O R C)

end Langlands.Stabilization.Global
