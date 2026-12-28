import Langlands.Stabilization.Elliptic.TorusLocalizationAssembly
import Langlands.Stabilization.Elliptic.AdelicTorusSingle
import Langlands.Stabilization.Elliptic.TorusLocalCocharacter

/-! # A single real place in the torus localization formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F

/-- An equivalence of representations commutes with the actions. -/
theorem equiv_comm {G V W : Type*} [Group G] [AddCommGroup V] [AddCommGroup W]
    {ρ : Representation ℤ G V} {τ : Representation ℤ G W} (D : ρ.Equiv τ) (g : G) (v : V) :
    D (ρ g v) = τ g (D v) :=
  LinearMap.congr_fun (D.isIntertwining' g) v

section Lattice

variable (L : Type) [Field L] [Algebra F L] (E : IntermediateField F (AlgebraicClosure F)) [Normal F E]
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (hT : IsTorus T.toGrp)

/-- Local coordinates of a cocharacter over a splitting field transform under the local Galois
group through the decomposition homomorphism and restriction to the splitting field. -/
theorem chart_extension_galois
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (s : Gal(AlgebraicClosure L/L)) (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)) :
    chart F L T j hT (cocharacterLattice.towerExtension F E K T
      (cocharacterLattice.galoisRepresentation F E T
        (AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s)) x)) =
      torusAction L (AlgebraicClosure L) (atField F L T) s
        (chart F L T j hT (cocharacterLattice.towerExtension F E K T x)) := by
  rw [cocharacterLattice.towerExtension_galois F E K T hs
    (AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s)) (decompositionMonoidHom L j s)
    (fun y => (AlgEquiv.restrictNormal_commutes (decompositionMonoidHom L j s) E y).symm) x]
  exact equiv_comm (chart F L T j hT) s _

/-- A cocharacter over the splitting field has norm zero for the local Galois group as soon as
its local coordinates do. -/
theorem norm_zero_of_chart
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    [Fintype Gal(AlgebraicClosure L/L)]
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (x' : cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap L (AlgebraicClosure L))).obj (atField F L T)))
    (hx' : chart F L T j hT (cocharacterLattice.towerExtension F E K T x) = x')
    (h : (∑ s : Gal(AlgebraicClosure L/L), torusAction L (AlgebraicClosure L) (atField F L T) s x') = 0) :
    (∑ s : Gal(AlgebraicClosure L/L), cocharacterLattice.galoisRepresentation F E T
      (AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s)) x) = 0 := by
  subst hx'
  apply (cocharacterLattice.towerExtension_bijective F E K T hs).1
  apply (chart F L T j hT).injective
  rw [map_zero, map_zero, map_sum, map_sum, ← h]
  exact Finset.sum_congr rfl fun s _ => chart_extension_galois T L E j hT hs s x

end Lattice

section Point

omit [NumberField F] in
theorem atEmbedding_eq_value (L : Type) [Field L] [Algebra F L]
    (E : IntermediateField F (AlgebraicClosure F)) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (u : (AlgebraicClosure L)ˣ) :
    atEmbedding F T E L j x u = atEmbeddingValue F E L T j x u := rfl

omit [NumberField F] in
theorem evalTop_eq_cocharacterValue (L : Type) [Field L] [Algebra F L]
    (v : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap L (AlgebraicClosure L))).obj
      (atField F L T)))
    (u : (AlgebraicClosure L)ˣ) :
    evalTop L (AlgebraicClosure L) ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) v u =
      WeilGm.cocharacterValue L (AlgebraicClosure L) (atField F L T)
        (CommGroupScheme.groupHom v) (AlgebraicClosure L) u := rfl

/-- `pointEquiv_value` with the local cocharacter kept as a variable. -/
theorem atEmbedding_point (L : Type) [Field L] [Algebra F L] (hT : IsTorus T.toGrp)
    (E : IntermediateField F (AlgebraicClosure F)) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (x' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap L (AlgebraicClosure L))).obj
      (atField F L T)))
    (hx' : chart F L T j hT (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) = x')
    (u : (AlgebraicClosure L)ˣ) :
    pointEquiv F L T (atEmbedding F T E L j x u) =
      WeilGm.cocharacterValue L (AlgebraicClosure L) (atField F L T)
        (CommGroupScheme.groupHom x') (AlgebraicClosure L) u := by
  have h1 := pointEquiv_value F E L T j hT x u
  rw [hx'] at h1
  exact (congrArg (pointEquiv F L T) (atEmbedding_eq_value T L E j x u)).trans
    (h1.trans (evalTop_eq_cocharacterValue T L x' u))

end Point

section RealPieces

variable (hT : IsTorus T.toGrp) (i : Embeddings F) (κ : fixedDual (geometricAction F T))
  (w : {w : NumberField.InfinitePlace F // w.IsReal})

theorem real_pairs (c : LocalTorusH1 F w.1.Completion T) (d : ℂˣ)
    (h : PairsAt T i κ (.inl w.1) (classEquiv F w.1.Completion T c) d) :
    HasInfiniteTorusValue w.1.Completion (atField F w.1.Completion T)
      (dualAt F T hT (.inl w.1) (i (.inl w.1)) κ) (classEquiv F w.1.Completion T c) d :=
  (pairsAt_iff F T hT (.inl w.1) κ i _ d).mp h

open scoped Classical in
/-- The sign representative of a local class at an infinite place is the local component of an
adelic cocycle whose projection has the corresponding values. -/
theorem infinite_component (hT : IsTorus T.toGrp) (E : IntermediateField F (AlgebraicClosure F))
    (ιP : PlaceEmbeddings F (AlgebraicClosure F)) (w : NumberField.InfinitePlace F)
    (c : LocalTorusH1 F w.Completion T)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (hproj : ∀ s, projected F T w.Completion (adeleInfiniteEvaluation F w) (ιP.infinite w) b s =
        if s = 1 then 1 else atEmbedding F T E w.Completion (ιP.infinite w) x (-1))
    (z : Cocycle Gal(AlgebraicClosure w.Completion/w.Completion)
      (Lie.AffinePoints (atField F w.Completion T).toGrp (AlgebraicClosure w.Completion)))
    (hz : IsLocallyConstant z.val) (hzc : lcClass z hz = classEquiv F w.Completion T c)
    (x' : cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap w.Completion (AlgebraicClosure w.Completion))).obj (atField F w.Completion T)))
    (hx' : chart F w.Completion T (ιP.infinite w) hT
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) = x')
    (hzf : ∀ σ, z.val σ = if σ = 1 then 1 else
      WeilGm.cocharacterValue w.Completion (AlgebraicClosure w.Completion) (atField F w.Completion T)
        (CommGroupScheme.groupHom x') (AlgebraicClosure w.Completion) (-1)) :
    IsLocalComponent F w.Completion T (adeleInfiniteEvaluation F w) (ιP.infinite w) b c := by
  let e := (pointEquiv F w.Completion T).symm.toMonoidHom
  have he : ∀ (σ : Gal(AlgebraicClosure w.Completion/w.Completion)) a,
      e (σ • a) = σ • e a := fun σ a => by
    apply (pointEquiv F w.Completion T).injective
    change pointEquiv F _ T ((pointEquiv F _ T).symm (σ • a)) =
      pointEquiv F _ T (σ • (pointEquiv F _ T).symm a)
    rw [pointEquiv_smul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hcz : c = lcClass (mapCocycle e he z) (hz.comp e) := by
    have : c = (classEquiv F w.Completion T).symm (lcClass z hz) := by
      rw [hzc, MulEquiv.symm_apply_apply]
    rw [this]
    rfl
  refine ⟨mapCocycle e he z, hz.comp e, hcz.symm, fun s => ?_⟩
  change (pointEquiv F w.Completion T).symm (z.val s) =
    projected F T w.Completion (adeleInfiniteEvaluation F w) (ιP.infinite w) b s
  rw [hzf s, hproj s]
  split_ifs
  · exact map_one _
  · apply (pointEquiv F w.Completion T).injective
    rw [MulEquiv.apply_symm_apply]
    exact (atEmbedding_point T w.Completion hT E (ιP.infinite w) x x' hx' (-1)).symm

open scoped Classical in
/-- A real class with the value prescribed by `PairsAt` is the local class at that real place
of a single-place adelic cocycle whose reduction has the same global value. -/
theorem real_realization (hreal : RealFundamentalClassStatement.{0}) (hT : IsTorus T.toGrp)
    (i : Embeddings F) (κ : fixedDual (geometricAction F T))
    (w : {w : NumberField.InfinitePlace F // w.IsReal}) (c : LocalTorusH1 F w.1.Completion T)
    (d : ℂˣ) (h : PairsAt T i κ (.inl w.1) (classEquiv F w.1.Completion T c) d) :
    ∃ a, (1, Pi.mulSingle w c, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ d := by
  obtain ⟨inst, x', hsum, hval, z, hz, hzc, hzf⟩ := real_pairs T hT i κ w c d h
  obtain ⟨α, hα⟩ : ∃ α : K, α * α = -1 :=
    (IsAlgClosed.isSquare (-1 : K)).imp fun _ h => h.symm
  obtain ⟨E, hDE, hs⟩ := AdelicLocalization.split_larger F T hT
    (FiniteGaloisIntermediateField.adjoin F {α})
  have hαE : α ∈ E.1 := hDE (FiniteGaloisIntermediateField.subset_adjoin F {α} rfl)
  have : NumberField E.1 := NumberField.of_module_finite F E.1
  let ιP : PlaceEmbeddings F K := ⟨fun v => i (.inr v), fun w => i (.inl w)⟩
  have hc : (realPlace ιP E.1 w.1).IsComplex := by
    rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
    intro hr
    unfold realPlace at hr
    have h1 := NumberField.ComplexEmbedding.isReal_iff.mp
      (NumberField.InfinitePlace.isReal_mk_iff.mp hr)
    let a : E.1 := ⟨α, hαE⟩
    have h2 := RingHom.congr_fun h1 a
    have h3 : realComplexEmbedding ιP E.1 w.1 a * realComplexEmbedding ιP E.1 w.1 a = -1 := by
      rw [← map_mul, show a * a = -1 from Subtype.ext hα, map_neg, map_one]
    have him : (realComplexEmbedding ιP E.1 w.1 a).im = 0 := Complex.conj_eq_iff_im.mp h2
    have hre := congrArg Complex.re h3
    simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at hre
    nlinarith [sq_nonneg (realComplexEmbedding ιP E.1 w.1 a).re]
  obtain ⟨y, hy⟩ := (chart F (Completion F (.inl w.1)) T (i (.inl w.1)) hT).surjective x'
  obtain ⟨x, hx⟩ := (cocharacterLattice.towerExtension_bijective F E.1 K T hs).2 y
  have hx' : chart F w.1.Completion T (ιP.infinite w.1) hT
      (cocharacterLattice.towerExtension F E.1 K T x) = x' := by
    rw [hx]
    exact hy
  have hnorm := norm_zero_of_chart T w.1.Completion E.1 (ιP.infinite w.1) hT hs x x' hx' hsum
  obtain ⟨b, hb, hgv, hproj, hfin, hinf⟩ := real_single T ιP E.1 w.1 hreal w.2 hc x hs hnorm
  have hloc := infinite_component T hT E.1 ιP w.1 c x b hproj z hz hzc x' hx' hzf
  refine ⟨reduction F T b hb, ⟨b, hb, fun v => ?_, fun w' => ?_, rfl⟩, ?_⟩
  · exact isLocalComponent_embedding F _ T _ hb (ιP.finite v) _ (hfin v)
  · change IsRealComponent F T w' b ((Pi.mulSingle w c : RealFamily F T) w')
    by_cases hw' : w' = w
    · subst hw'
      rw [Pi.mulSingle_eq_same]
      exact isLocalComponent_embedding F _ T _ hb (ιP.infinite w'.1) _ hloc
    · rw [Pi.mulSingle_eq_of_ne hw']
      exact isLocalComponent_embedding F _ T _ hb _ _
        (hinf w'.1 fun h => hw' (Subtype.ext h))
  · have hd : d = κ.val (ofAdd (cocharacterLattice.towerExtension F E.1 K T x)) := by
      rw [← hval, ← hy, ← hx]
      exact pushFixed_apply (chart F (Completion F (.inl w.1)) T (i (.inl w.1)) hT)
        (restrictDual (geometricAction F T)
          (decompositionMonoidHom (Completion F (.inl w.1)) (i (.inl w.1))) κ) _
    rw [hd]
    exact hgv κ

end RealPieces

end Langlands.Stabilization.Elliptic.TorusTransfer
