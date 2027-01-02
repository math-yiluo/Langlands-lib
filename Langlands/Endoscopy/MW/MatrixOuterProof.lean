import Langlands.Endoscopy.MW.MatrixOuter
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixConjugation
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Torus.WeylImageFinite
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Finiteness and local constancy of the pinned normalizer action -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Topology
open Langlands.GroupScheme.GeneralLinear Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.MW
open Parameter

namespace MatrixOuter

/-- Closedness uses both conjugation and inverse conjugation. -/
private theorem closed_normalizer {A : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (B : Subgroup A) (hB : IsClosed (B : Set A)) :
    IsClosed (Subgroup.normalizer (B : Set A) : Set A) := by
  let S (b : B) := {x : A | x * b.val * x⁻¹ ∈ B} ∩ {x : A | x⁻¹ * b.val * x ∈ B}
  have h : (Subgroup.normalizer (B : Set A) : Set A) = ⋂ b : B, S b := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx b
      exact ⟨(Subgroup.mem_normalizer_iff.mp hx _).mp b.property,
        (Subgroup.mem_normalizer_iff''.mp hx _).mp b.property⟩
    · intro hx y
      refine ⟨fun hy => (hx ⟨y, hy⟩).1, fun hy => ?_⟩
      simpa [mul_assoc] using (hx ⟨x * y * x⁻¹, hy⟩).2
  rw [h]
  exact isClosed_iInter fun b => (hB.preimage ((continuous_id.mul continuous_const).mul
    continuous_inv)).inter (hB.preimage ((continuous_inv.mul continuous_const).mul continuous_id))

/-- A countable compact cover of the fibers detects openness without assuming
continuity of the action. -/
private theorem open_kernel {A D : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [BaireSpace A] [T2Space A] [Group D]
    (π : A →* D) [Finite π.range] (h : ∀ a : D, IsSigmaCompact {x | π x = a}) :
    IsOpen {x | π x = 1} := by
  choose K hc he using h
  let U := fun i : π.range × ℕ => K i.1.val i.2
  have hU : ⋃ i, U i = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ ⋃ n, K (π x) n := by rw [he]; exact rfl
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨(⟨π x, x, rfl⟩, n), hn⟩
  obtain ⟨⟨a, n⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := U) (fun i => (hc i.1.val i.2).isClosed) hU
  have ha (z) (hz : z ∈ K a.val n) : π z = a.val := by
    show z ∈ {y | π y = a.val}
    rw [← he]
    exact Set.mem_iUnion.mpr ⟨n, hz⟩
  refine π.ker.isOpen_of_mem_nhds (g := x⁻¹ * x) (Filter.mem_of_superset
    ((isOpenMap_mul_left x⁻¹).image_mem_nhds (mem_interior_iff_mem_nhds.mp hx)) ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, ha x (interior_subset hx), ha y hy,
    inv_mul_cancel]

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {n : ℕ} (R : MatrixRepresentation G (Fin n))

omit [IsAffineHom G.X.hom] in
/-- The matrix identity gives the corresponding square of group schemes. -/
private theorem conjugation_square (hG : IsConnectedReductive G)
    {x : ComplexGL n} {σ : CategoryTheory.Aut G} (hx : Implements R x σ) :
    R.conjugate (CocharacterDiagonal.rationalMatrixPoint (R := CommRingCat.of ℂ) x) =
      σ.asIso.hom ≫ R := by
  have := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ G.X.hom
  let S := MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)
  have : Mono S.hom.hom := inferInstanceAs (Mono (𝟙 _))
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  apply S.rationalMatrix_injective
  have hs (T : MatrixRepresentation G (Fin n)) : S.rationalMatrix (y ≫ T.hom.hom) =
      T.rationalMatrix y := by
    rw [← MatrixRepresentation.rationalMatrix_restrict]
    exact congrArg (fun Z : MatrixRepresentation G (Fin n) => Z.rationalMatrix y)
      (Category.comp_id T)
  rw [hs, hs, MatrixRepresentation.conjugate_rationalMatrix,
    MatrixRepresentation.standard_rationalMatrix_rationalMatrixPoint]
  exact (hx y).symm.trans (R.rationalMatrix_restrict σ.asIso.hom y).symm

/-- The pinned lifts normalize the represented torus, whose ambient Weyl
image is finite even if the torus is not maximal in the general linear group. -/
private theorem finite_action (hR : IsClosedSubgroup R)
    (π : Subgroup.normalizer (R.rationalMatrix.range : Set (ComplexGL n)) →* p.basedRootDatumAut)
    (hπ : ∀ x, ∃ g : rationalPoints G,
      Implements R (R.rationalMatrix g * x.val) (p.basedRootDatumAutLift (π x))) :
    Finite π.range := by
  let i := p.inclusion ≫ R
  have hi : IsClosedSubgroup i := p.isMaximalTorus.2.1.comp hR
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)).X.hom :=
    GeneralLinear.smoothStatement _ _
  have : Finite (weylImage i) := splitTorusWeylImageFinite ℂ _ p.torus p.isSplitTorus i hi
  have hm (a : π.range) : a.val.val.weightEquiv ∈ weylImage i := by
    obtain ⟨a, x, rfl⟩ := a
    obtain ⟨g, hg⟩ := hπ x
    let y := CocharacterDiagonal.rationalMatrixPoint (R := CommRingCat.of ℂ)
      (R.rationalMatrix g * x.val)
    have hy : IsNormalizingPoint i y (p.basedRootDatumAutTorusLift (π x)).asIso := by
      unfold IsNormalizingPoint i
      rw [Category.assoc, ← MatrixRepresentation.conjugate, conjugation_square R p.isConnectedReductive hg,
        ← Category.assoc, p.basedRootDatumAutLift_square, Category.assoc]
    let z : normalizerPoints i := ⟨y, _, hy⟩
    refine ⟨z, ?_⟩
    rw [← p.basedRootDatumAutTorusLift_character (π x)]
    exact LinearEquiv.ext (weylAction_eq i (n := z) hy)
  apply Finite.of_injective (fun a : π.range => (⟨_, hm a⟩ : weylImage i))
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply StarActionIndependence.equiv_ext_of_weightMap
  intro χ
  exact DFunLike.congr_fun (congrArg Subtype.val h) χ

/-- Projecting to the outer automorphisms recovers the pinned lift
uniquely from its coset of implementing matrices. -/
private theorem unique_action (hR : IsClosedSubgroup R) {x : ComplexGL n}
    {a b : p.basedRootDatumAut} {g h : rationalPoints G}
    (ha : Implements R (R.rationalMatrix g * x) (p.basedRootDatumAutLift a))
    (hb : Implements R (R.rationalMatrix h * x) (p.basedRootDatumAutLift b)) : a = b := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence ℂ G p.isConnectedReductive
  obtain ⟨inn, f, hinn, -, hker, hf⟩ := pinnedAutomorphismGroup ℂ G A p q hq
  let k := g * h⁻¹
  have hk : f (Aut.of (G.innerIso k)) = 1 := by
    change Aut.of (G.innerIso k) ∈ f.ker
    rw [hker]
    exact ⟨k ≫ q.hom.hom, (hinn _).trans (congrArg Aut.of
      (SplitPinning.innerAction_basePointIso_lift hq k))⟩
  have hc := implements_mul R (implements_inner R k) hb
  rw [show R.rationalMatrix k * (R.rationalMatrix h * x) = R.rationalMatrix g * x by
    simp [k, mul_assoc]] at hc
  have he := congrArg f (implements_unique R hR p.isConnectedReductive ha hc)
  rwa [map_mul, hk, one_mul, hf, hf] at he

end MatrixOuter

open MatrixOuter

/-- The pinned action on the full normalizer has finite discrete image. -/
theorem matrixOuter : MatrixOuterStatement := by
  intro G _ p n R hR
  obtain ⟨π, h₀, hπ⟩ := exists_normalizerAction R p hR (exists_lift_conj R hR p.isConnectedReductive)
  have he (x) (a : p.basedRootDatumAut) : π x = a ↔ ∃ g : rationalPoints G,
      Implements R (R.rationalMatrix g * x.val) (p.basedRootDatumAutLift a) := by
    refine ⟨fun e => e ▸ hπ x, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨h, hh⟩ := hπ x
    exact unique_action p R hR hh hg
  have hfin := finite_action p R hR π hπ
  refine ⟨π, hfin, ?_, h₀, he⟩
  let N := Subgroup.normalizer (R.rationalMatrix.range : Set (ComplexGL n))
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  let : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SigmaCompactSpace (Fin n → Fin n → ℂ))
  let : SigmaCompactSpace (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let : SigmaCompactSpace (ComplexGL n) := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let : LocallyCompactSpace (ComplexGL n) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology ℂ G.X
  have hB : IsClosed (R.rationalMatrix.range : Set (ComplexGL n)) :=
    (R.isClosedEmbedding_rationalMatrix hR).isClosed_range
  have hN : IsClosed (N : Set (ComplexGL n)) := closed_normalizer _ hB
  let : SigmaCompactSpace N := hN.sigmaCompactSpace
  let : LocallyCompactSpace N := hN.locallyCompactSpace
  apply open_kernel π
  intro a
  let S : Set (N × ComplexGL n) := {z | z.2 ∈ R.rationalMatrix.range ∧
    Implements R (z.2 * z.1.val) (p.basedRootDatumAutLift a)}
  have hS : IsClosed S := by
    refine (hB.preimage continuous_snd).inter ?_
    change IsClosed {z : N × ComplexGL n | ∀ y : rationalPoints G,
      R.rationalMatrix (y ≫ (p.basedRootDatumAutLift a).asIso.hom.hom.hom) =
        z.2 * z.1.val * R.rationalMatrix y * (z.2 * z.1.val)⁻¹}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_eq continuous_const
    exact ((continuous_snd.mul (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).mul (continuous_snd.mul (continuous_subtype_val.comp continuous_fst)).inv
  have hs : Prod.fst '' S = {x | π x = a} := by
    ext x
    rw [Set.mem_ofPred_eq, he]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨g, rfl⟩, h⟩, rfl⟩
      exact ⟨g, h⟩
    · rintro ⟨g, h⟩
      exact ⟨(x, R.rationalMatrix g), ⟨⟨g, rfl⟩, h⟩, rfl⟩
  rw [← hs]
  exact (isSigmaCompact_univ.of_isClosed_subset hS (Set.subset_univ _)).image continuous_fst

end Langlands.Endoscopy.MW
