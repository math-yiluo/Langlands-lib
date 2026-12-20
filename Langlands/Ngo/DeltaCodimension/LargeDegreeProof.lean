import Langlands.Ngo.DeltaCodimension.LargeDegree
import Langlands.Ngo.DeltaCodimension.SectionIncidenceProof
import Langlands.Ngo.DeltaCodimension.DiscFrames
import Langlands.Ngo.DeltaCodimension.FramedCover
import Langlands.Ngo.DeltaCodimension.GeneratorExtensionProof
import Langlands.Ngo.DeltaCodimension.ToralDiscProof
import Langlands.Ngo.Hitchin.CameralWeightProof
import Langlands.Ngo.Hitchin.CoefficientFamily
import Langlands.Ngo.Hitchin.DeltaExtensionProof
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Hitchin.WeightedTwistProof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Ngo.Local.LieDefectIndexProof
import Langlands.Ngo.ToralPolynomialityProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistLinearizationProof
import Langlands.LinearAlgebra.RootDatumFaceTransport

/-! # Codimension of a constant defect stratum for large degree -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped ENat

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

open scoped Langlands.Ngo.Local

attribute [local instance] finite_weylGroup

local instance {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

private theorem goodCharacteristic_map {k : Type u} [Field k] {ι M N ι' M' N' : Type*}
    [Finite ι] [Finite ι'] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N'] {P : RootDatum ι M N} {Q : RootDatum ι' M' N'}
    (i : RootPairing.Equiv P Q) (b : P.Base) (h : GoodCharacteristic k b) :
    GoodCharacteristic k (b.map i) := by
  suffices he : coxeterBound b = coxeterBound (b.map i) by
    unfold GoodCharacteristic at h ⊢
    rwa [← he]
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ι'
  unfold coxeterBound
  rw [← Finset.map_univ_equiv i.indexEquiv, Finset.sup_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding,
    Langlands.LinearAlgebra.RootDatumFaceTransport.height_map]

section Arc

variable {K Ω : Type u} [Field K] [Field Ω] {ι : Type v} [Finite ι]
  {M : Type w} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
  [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']
  {P : RootDatum ι M M'}

omit [Finite ι] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
private theorem recover_arc (G : ToralGenerators Ω P)
    (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) :
    invariantArc G (fun i => a (G.equiv (MvPolynomial.X i))) = a := by
  have he : MvPolynomial.aeval (fun i => a (G.equiv (MvPolynomial.X i))) =
      a.comp G.equiv.toAlgHom := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  ext x
  unfold invariantArc
  rw [he]
  simp

/-- Scalar extension of generators reconstructs the given arc. A free lift
then witnesses the split defect in the prescribed coordinates. -/
private theorem split_of_arc [IsAlgClosed Ω] [P.IsReduced]
    [Finite P.weylGroup] (β : P.Base) (hchar : GoodCharacteristic Ω β)
    (φ : K →+* Ω) (F : ToralGenerators K P)
    (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    (z : Fin (Module.finrank ℤ M) → PowerSeries Ω)
    (hz : letI := φ.toAlgebra
          ∀ i, z i = a (invariantScalarMap K Ω P (F.equiv (MvPolynomial.X i))))
    (ha : a (rootDiscriminant Ω P) ≠ 0) (d : ℕ)
    (hd : ∀ x, Local.IsCameralLift a x →
      ∀ h : Local.HasFreeOrbit (LaurentSeries Ω) (toralAction Ω P) x,
        2 * d + Local.cameralConductor P x h = Local.discriminantOrder a) :
    HasSplitDefect φ F z d := by
  let := φ.toAlgebra
  obtain ⟨⟨G, hG, _⟩, base_change⟩ := generatorExtension K Ω φ ι M M' P F
  have coord : z = (fun i => a (G.equiv (MvPolynomial.X i))) := by
    funext i
    rw [hz i, ← base_change G hG (MvPolynomial.X i), MvPolynomial.map_X]
  refine ⟨G, hG, ?_⟩
  rw [coord, recover_arc]
  obtain ⟨⟨x, hx⟩, hall⟩ := Local.cameralMonodromyOfRegularArc Ω ι M M' P β hchar a ha
  obtain ⟨h, _⟩ := hall x hx
  exact ⟨ha, x, hx, h, hd x hx h⟩

end Arc

set_option maxHeartbeats 2400000 in
/-- For sufficiently large degree, the locus of constant defect `d` in the
generically regular open has codimension at least `d` (Ngô, Proposition 5.7.2). -/
theorem largeDegree : LargeDegreeStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ G _ p hg ι _ M M' _ _ _ _ _ _ P _ i Θ _ _ ρ act ha B δ E H R _ _
    s F hs hd hf d
  have hc := goodCharacteristic_map i p.base hg
  have hα := ToralTwistLinearizationStatement.hasWeightedLinearization p i E
    toralTwistLinearization hg ha
  obtain ⟨N, hN⟩ := sectionIncidence.{u,v,u,z} k X ι M M' P (p.base.map i) hc _
    (hα.isLinearCoefficientFamily X weightedTwist) d
  refine ⟨max N (2 * Curve.genus X), ?_⟩
  intro D hroot hD C T π rs A _ e σ hπ hσ U Δ
  have hgD : 2 * (Curve.genus X : ℤ) < Curve.degree X D := by omega
  have hnD : (N : ℤ) < Curve.degree X D := by omega
  have : IsFinite B.cover.left := (toralTwistCover k P (p.base.map i) hc X.hom ρ act B).1
  have : IsFinite π.left := inferInstanceAs (IsFinite (E.twistedCover D).left)
  have hi : DeltaExtensionInvariant U.left Δ :=
    cameralDeltaExtensionInvariant _ X A T C π rs H.group σ hπ (evaluation X e)
      _ Θ (weylAction act) R F M (deckCharacterAction act)
  obtain ⟨W, hsum, hdisc⟩ :=
    cameralWeight k X (p.base.map i) hc B E H R s F hs hd hf D hroot hgD A e σ hπ hσ
  let j := regularInclusion X rs (evaluation X e)
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsOpenImmersion j.left :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (genericallyRegular X rs (evaluation X e)).ι)
  have : IsLocallyNoetherian U.left := isLocallyNoetherian_of_isOpenImmersion j.left
  refine (hN D hnD A U e j W Δ hi ?_ ?_).2
  · intro Ω _ _ b
    obtain ⟨S, hS, h⟩ := hsum Ω b
    exact ⟨S, hS, h.symm⟩
  · intro K _ _ t η Ω _ _ φ b hb x hx _
    obtain ⟨hreg, hw⟩ := hdisc K t η Ω φ b hb x hx
    let b' := pointSection e (b ≫ j.left) (by simpa using hb :
      (b ≫ j.left) ≫ A.hom = Spec.map (ofHom φ) ≫ t)
    -- The generators and both frames are chosen over the field of the disc.
    let := (Spec.preimage t).hom.toAlgebra
    have hcK : GoodCharacteristic K (p.base.map i) := by
      unfold GoodCharacteristic at hc ⊢
      rwa [← Algebra.ringChar_eq k K]
    obtain ⟨G'⟩ := toralPolynomiality K ι M M' P (p.base.map i) hcK
    obtain ⟨r⟩ := DiscCover.lineFrame η.toCurve D
    obtain ⟨s'⟩ := DiscCover.torsorFrame η.toCurve ρ
    obtain ⟨τ, hτ⟩ := toralDisc E η r s' G'
    -- Restrict the extended section in these frames to get the arc over Ω.
    let := φ.toAlgebra
    let := (Spec.preimage (Spec.map (ofHom φ) ≫ t)).hom.toAlgebra
    obtain ⟨a, harc, ha⟩ := hτ φ rfl b'
    let d' := Spec.map (ofHom (PowerSeries.map φ)) ≫ η.toCurve
    let q := discPoint η φ rfl b'
    let rΩ := r.restrict (discMap η φ)
    let sΩ := ρ.F.map (discMap η φ).op s'
    have hne := DiscCover.discriminant_ne_zero E d' rΩ sΩ q a ha hreg
    have hcΩ : GoodCharacteristic Ω (p.base.map i) := by
      unfold GoodCharacteristic at hc ⊢
      rwa [← Algebra.ringChar_eq k Ω]
    obtain ⟨hfin, -, hindex⟩ := Local.lieDefectIndex Ω ι M M' P (p.base.map i) hcΩ a hne
    -- The equivariant pullback identifies the geometric weight with this Lie defect.
    obtain ⟨f, hf'⟩ := (hs (Over.mk d')).surjective sΩ
    have hsq := DiscCover.framed_square E H σ hσ d' rΩ sΩ q a ha s F hf f hf'
    refine ⟨G', τ, split_of_arc (p.base.map i) hcΩ φ G' a _ harc hne _ ?_⟩
    rw [hw a hne hsq]
    exact hindex

end Langlands.Ngo.DeltaCodimension
