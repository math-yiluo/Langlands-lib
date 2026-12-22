import Langlands.GroupScheme.Absolute.SemisimplePointMaximalTorusProof
import Langlands.GroupScheme.Absolute.AutomorphismStableBorelProof
import Langlands.GroupScheme.Absolute.BorelNormalizerProof
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.FiniteOrderStableMaximalTorusReduction
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.TorusGeneratedEnvelope
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # A twisted automorphism with a fixed semisimple power-defect preserves a Borel pair -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Matrix
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace TwistedStableBorelPair

private theorem exists_eigenbasis {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {f : Module.End k (Fin n → k)} (hf : f.IsSemisimple) :
    ∃ (b : Module.Basis (Fin n) k (Fin n → k)) (ev : Fin n → k),
      ∀ j, f (b j) = ev j • b j := by
  classical
  let S : Set (Fin n → k) := ⋃ a : k, (f.eigenspace a : Set (Fin n → k))
  have hS : Submodule.span k S = ⊤ := by
    simpa only [S, Submodule.span_iUnion, Submodule.span_eq] using hf.iSup_eigenspace_eq_top
  let b₀ := Module.Basis.ofSpan hS.ge
  let e := b₀.indexEquiv (Pi.basisFun k (Fin n))
  let b := b₀.reindex e
  have hb (j : Fin n) : ∃ a : k, b j ∈ f.eigenspace a := by
    apply Set.mem_iUnion.mp
    exact Module.Basis.ofSpan_subset hS.ge ⟨e.symm j, (b₀.reindex_apply e j).symm⟩
  choose ev hev using hb
  exact ⟨b, ev, fun j => Module.End.mem_eigenspace_iff.mp (hev j)⟩

private theorem exists_diagonal_basis_change {k : Type u} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (hx : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) k))) :
    ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        (GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).X,
      GeneralLinear.IsDiagonalGL ((ρ.conjugate g).rationalMatrix x) := by
  obtain ⟨b, ev, hb⟩ := exists_eigenbasis hx
  let c := MatrixRepresentation.basisCoordinateGL b
  let A : Matrix (Fin n) (Fin n) k := ρ.rationalMatrix x
  let D : Matrix (Fin n) (Fin n) k := Matrix.diagonal ev
  have hcols : A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k) =
      (↑c⁻¹ : Matrix (Fin n) (Fin n) k) * D := by
    ext i j
    change (A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k)) i j =
      ((↑c⁻¹ : Matrix (Fin n) (Fin n) k) * Matrix.diagonal ev) i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ b j) i = b j i * ev j
    simpa only [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, mul_comm (ev j) (b j i)]
      using congrFun (hb j) i
  refine ⟨MatrixRepresentation.basisCoordinatePoint b, fun i j hij => ?_⟩
  have hdiag :
      ((ρ.conjugate (MatrixRepresentation.basisCoordinatePoint b)).rationalMatrix x :
        Matrix (Fin n) (Fin n) k) = D := by
    rw [MatrixRepresentation.conjugate_rationalMatrix,
      MatrixRepresentation.rationalMatrix_basisCoordinatePoint]
    change (↑c : Matrix (Fin n) (Fin n) k) * A * (↑c⁻¹ : Matrix (Fin n) (Fin n) k) = D
    rw [Matrix.mul_assoc, hcols, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]
  rw [hdiag]
  exact Matrix.diagonal_apply_ne _ hij

/-- A semisimple matrix point lifts to the inverse image of a diagonal torus after
changing the basis of a closed matrix embedding. -/
private theorem exists_diagonalizable_subgroup_of_matrix {k : Type u} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ} (ρ : MatrixRepresentation H (Fin n))
    (hρ : IsClosedSubgroup ρ) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X)
    (hx : Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix x : Matrix (Fin n) (Fin n) k))) :
    ∃ (L : GroupScheme (Spec (CommRingCat.of k))) (ℓ : L ⟶ H)
      (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ L.X),
      y ≫ ℓ.hom.hom = x ∧
        ∃ (Λ : Type u) (_ : AddCommGroup Λ) (_ : AddGroup.FG Λ),
          Nonempty (L ≅ (Diagonalizable.groupScheme (CommRingCat.of k) Λ).toGrp) := by
  obtain ⟨g, hg⟩ := exists_diagonal_basis_change ρ x hx
  let R := CommRingCat.of k
  let ρ' := ρ.conjugate g
  have hρ' : IsClosedSubgroup ρ' := hρ.comp_iso ((GeneralLinear.groupScheme (Fin n) R).innerIso g)
  let d := GeneralLinear.diagonalTorus (Fin n) R
  let z := x ≫ ρ'.hom.hom
  have hz : GeneralLinear.IsDiagonalGL (GeneralLinear.pointsEquiv (Fin n) R _ z) := by
    intro i j hij
    have hentry := hg i j hij
    rw [MatrixRepresentation.rationalMatrix_apply, Matrix.GeneralLinearGroup.map_apply] at hentry
    exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
      (hentry.trans (map_zero _).symm)
  let t := GeneralLinear.diagonalLocusLift z hz ≫ GeneralLinear.locusToDiagonalTorus (Fin n) R
  have ht : t ≫ d.hom.hom = z := by
    simp only [t, d, Category.assoc, GeneralLinear.locusToDiagonalTorus_comp]
    exact GeneralLinear.diagonalLocusLift_comp z hz
  let pb := subgroupIntersection_isPullback d ρ'
  exact ⟨subgroupIntersection d ρ', subgroupIntersectionSnd d ρ', pb.lift t x ht,
    pb.lift_snd t x ht,
    exists_diagonalizableIso_of_isClosedSubgroup_splitTorus
      (isSplitTorus_splitTorus (ULift.{u} (Fin n))) (subgroupIntersectionFst d ρ')
      (isClosedSubgroup_subgroupIntersectionFst d hρ')⟩

/-- Over an algebraically closed field, a rational point of a Borel subgroup whose image is
semisimple lies in a maximal torus of the ambient group contained in the Borel subgroup. -/
theorem exists_maximalTorus_through_point {k : Type u} [Field k] [IsAlgClosed k]
    {G B : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] {i : B ⟶ G} (hi : IsBorelSubgroup i)
    (b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ B.X)
    (hx : ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
      Module.End.IsSemisimple
        (Matrix.toLin' (ρ.rationalMatrix (b ≫ i.hom.hom) : Matrix (Fin n) (Fin n) k))) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (f : T.toGrp ⟶ B)
      (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.toGrp.X),
      IsMaximalTorus (f ≫ i) ∧ y ≫ f.hom.hom = b := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement k G inferInstance inferInstance
  have hsem : Module.End.IsSemisimple (Matrix.toLin' ((ρ.restrict i).rationalMatrix b :
      Matrix (Fin n) (Fin n) k)) := by
    rw [MatrixRepresentation.rationalMatrix_restrict]
    exact hx n ρ
  obtain ⟨L, ℓ, y, hy, hL⟩ :=
    exists_diagonalizable_subgroup_of_matrix (ρ.restrict i) (hi.isClosedSubgroup.comp hρ) b hsem
  let : Smooth B.X.hom := hi.smooth
  let : IsAffineHom B.X.hom := hi.isClosedSubgroup.isAffineHom
  let : ConnectedSpace B.X.left := hi.connectedSpace
  obtain ⟨T, j, _, hj, f, hf⟩ := borelMaximalTorus k G B i hi
  have hfmax : IsMaximalTorus f := IsMaximalTorus.of_comp hi.isClosedSubgroup (hf ▸ hj)
  obtain ⟨U, Q, a, q, ha, hUs, hUc, hU, hnorm, hq, hQ⟩ :=
    solvableTorusQuotient k B hi.isSolvableGroupScheme
  obtain ⟨σ, hσ⟩ := solvableSplitExtension k B hi.isSolvableGroupScheme
    U Q a q ha hUs hUc hU hnorm hq hQ
  have : IsIso (f ≫ q) := isIso_comp_of_section_of_isUnipotent
    hi.isSolvableGroupScheme hU hnorm hq.2.2.2 hQ σ hσ f hfmax
  let sectionHom := inv (f ≫ q) ≫ f
  have hsection : sectionHom ≫ q = 𝟙 _ := by
    change (inv (f ≫ q) ≫ f) ≫ q = 𝟙 _
    rw [Category.assoc, IsIso.inv_hom_id]
  let : Mono a.hom.hom := ha.mono_overHom
  let : Smooth U.X.hom := hUs
  let : IsAffineHom U.X.hom := ha.isAffineHom
  obtain ⟨v₀, hv⟩ := TrigonalizableSectionConjugacySmooth.exists_eq_comp_inner
    a q hq.2.2.2.symm hU ℓ hL sectionHom hsection
  let v := v₀ ≫ a.hom.hom
  let m := ℓ ≫ q ≫ inv (f ≫ q)
  have hfactor : ℓ = m ≫ f ≫ (B.innerIso v).hom := by
    simpa only [m, sectionHom, v, Category.assoc] using hv
  refine ⟨T, f ≫ (B.innerIso v).hom, y ≫ m.hom.hom, ?_, ?_⟩
  · have h : (f ≫ (B.innerIso v).hom) ≫ i = j ≫ (G.innerIso (v ≫ i.hom.hom)).hom := by
      rw [Category.assoc, innerIso_hom_comp i v, ← Category.assoc, hf]
    rw [h]
    exact hj.comp_iso _
  · rw [Category.assoc, ← Grp.comp_hom_hom, ← hfactor, hy]

/-! ### Iterates, powers and inner automorphisms -/

/-- A compatibility `e₁ ≫ j = j ≫ e₂` passes to the `n`-fold composites of `e₁` and `e₂`. -/
private theorem iterate_trans_hom_comp {C : Type*} [Category C] {X Y : C} (j : X ⟶ Y)
    (e₁ : X ≅ X) (e₂ : Y ≅ Y) (h : e₁.hom ≫ j = j ≫ e₂.hom) (n : ℕ) :
    ((fun e : X ≅ X => e ≪≫ e₁)^[n] (Iso.refl X)).hom ≫ j =
      j ≫ ((fun e : Y ≅ Y => e ≪≫ e₂)^[n] (Iso.refl Y)).hom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Iso.trans_hom,
      Iso.trans_hom, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

/-- The `m`-th power in `Aut X` is the `m`-fold composite of the automorphism. -/
private theorem aut_pow_asIso {C : Type*} [Category C] {X : C} (α : X ≅ X) (m : ℕ) :
    ((Aut.of α) ^ m).asIso = (fun e : X ≅ X => e ≪≫ α)^[m] (Iso.refl X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Aut.mul_asIso, ih, Function.iterate_succ_apply']

/-- A point over a test scheme obtained from a base point by restriction is the constant
point. -/
private theorem comp_eq_constantPoint {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))}
    {W : Over (Spec (CommRingCat.of k))} (t : W ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X) :
    t ≫ x = H.constantPoint x W := by
  unfold constantPoint
  congr 1
  apply Over.OverMorphism.ext
  simpa using Over.w t

/-- On rational points, the inner automorphism of a rational point `g` is conjugation by
`g`. -/
private theorem rationalPoints_map_innerIso_hom {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (g z : rationalPoints G) :
    rationalPoints.map (G.innerIso g).hom z = g * z * g⁻¹ := by
  rw [rationalPoints.map_apply, comp_innerIso_hom, ← comp_eq_constantPoint (𝟙 _) g,
    Category.id_comp]

/-- An automorphism of `B` fixing the rational point `x` carries the centralizer of `x` into
itself. -/
private theorem range_comp_le_pointCentralizer {k : Type u} [Field k]
    {B C : GroupScheme (Spec (CommRingCat.of k))} (x : rationalPoints B) {c : C ⟶ B}
    (hc : (B.pointCentralizer x).IsRepresentedBy c) (e : B ≅ B)
    (he : x ≫ e.hom.hom.hom = x) :
    SubgroupFunctor.range (c ≫ e.hom) ≤ B.pointCentralizer x := by
  intro T z hz
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  have hy : y ≫ c.hom.hom ∈ (B.pointCentralizer x).carrier T := by
    rw [← hc.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  rw [mem_pointCentralizer] at hy ⊢
  have hx : toUnit T ≫ x = (toUnit T ≫ x) ≫ e.hom.hom.hom := by
    rw [Category.assoc, he]
  rw [Grp.comp_hom_hom, ← Category.assoc, hx, ← MonObj.mul_comp, ← MonObj.mul_comp, hy]

end TwistedStableBorelPair

open TwistedStableBorelPair in
/-- **A twisted automorphism with an inner semisimple power fixes a Borel pair.** Let `A` be
a connected reductive group over an algebraically closed field `K` of characteristic zero, `τ`
an automorphism of `A`, and `t` a semisimple rational point of `A` fixed by `τ` such that the
`m`-fold composite `τ^m` (for some `m > 0`) is the inner automorphism `Int(t)`. Then `τ` maps
some Borel pair `(B, T)` of `A` into itself: there are automorphisms `e` of `B` and `d` of `T`
with `i ≫ τ = e ≫ i` and `j ≫ τ = d ≫ j`.

Such a `τ` is a semisimple automorphism, and the conclusion is a case of R. Steinberg's
theorem that a semisimple automorphism of a connected linear algebraic group fixes a Borel
subgroup and a maximal torus in it (*Endomorphisms of linear algebraic groups*, Mem. Amer.
Math. Soc. 80 (1968), §7). -/
def TwistedStableBorelPairStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (A : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive A →
    ∀ (τ : A ≅ A) (m : ℕ), 0 < m → ∀ t : rationalPoints A,
      (fun e : A ≅ A => e ≪≫ τ)^[m] (Iso.refl _) = A.innerIso t →
      (∀ (n : ℕ) (ρ : MatrixRepresentation A (Fin n)),
        Module.End.IsSemisimple
          (Matrix.toLin' (ρ.rationalMatrix t : Matrix (Fin n) (Fin n) K))) →
      rationalPoints.mapEquiv τ t = t →
      ∃ (B : GroupScheme (Spec (CommRingCat.of K)))
        (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : B ⟶ A) (j : T.toGrp ⟶ A),
        IsBorelPair i j ∧ ∃ (e : B ≅ B) (d : T.toGrp ≅ T.toGrp),
          i ≫ τ.hom = e.hom ≫ i ∧ j ≫ τ.hom = d.hom ≫ j

open TwistedStableBorelPair SolvableFiniteOrderStableMaximalTorus
  FiniteOrderStableMaximalTorus in
/-- Proof of `TwistedStableBorelPairStatement`: a `τ`-stable Borel subgroup `B` contains `t`
(it is normalized by `t`); a maximal torus of the identity component of the centralizer of
`t` in `B`, stable under the restriction of `τ`, is the stable maximal torus. -/
theorem twistedStableBorelPair : TwistedStableBorelPairStatement.{u} := by
  intro K _ _ _ A hGr τ m hm t hτm hss hτt
  have := hGr.smooth
  have := hGr.isAffineHom
  have := hGr.connectedSpace
  -- A `τ`-stable Borel subgroup `b : B ⟶ A`.
  obtain ⟨B, b, gB, hb, hgB⟩ := automorphismStableBorel K A (Aut.of τ)
  have hgB' : gB ≫ b = b ≫ τ.hom := hgB
  have : Smooth B.X.hom := hb.smooth
  have : IsAffineHom B.X.hom := hb.isClosedSubgroup.isAffineHom
  have : ConnectedSpace B.X.left := hb.connectedSpace
  have : IsClosedImmersion b.hom.hom.left := hb.isClosedSubgroup
  have hbmono : Mono b.hom.hom := Over.mono_of_mono_left _
  have : IsIso gB := (hb.comp_iso τ).maximal B b gB hb.isClosedSubgroup hb.smooth
    hb.connectedSpace hb.isSolvableGroupScheme hgB'
  let eB : B ≅ B := asIso gB
  have heB : eB.hom ≫ b = b ≫ τ.hom := hgB'
  -- `t` lies in `B`, since it normalizes `B`.
  let ψ := (fun e : B ≅ B => e ≪≫ eB)^[m] (Iso.refl B)
  have hψ : ψ.hom ≫ b = b ≫ (A.innerIso t).hom := by
    rw [← hτm]
    exact iterate_trans_hom_comp b eB τ heB m
  have hkey : ∀ y : rationalPoints B,
      t * (y ≫ b.hom.hom) * t⁻¹ = (y ≫ ψ.hom.hom.hom) ≫ b.hom.hom := by
    intro y
    rw [← rationalPoints_map_innerIso_hom, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, ← hψ, Grp.comp_hom_hom, Category.assoc]
  have htmem : t ∈ (SubgroupFunctor.range b).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    rw [← borelNormalizer K A B b hb, Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
      exact SubgroupFunctor.mem_range.mpr ⟨y ≫ ψ.hom.hom.hom, (hkey y).symm⟩
    · intro hz
      obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hz
      refine SubgroupFunctor.mem_range.mpr ⟨y ≫ ψ.inv.hom.hom, ?_⟩
      have h := hkey (y ≫ ψ.inv.hom.hom)
      have h2 : (y ≫ ψ.inv.hom.hom) ≫ ψ.hom.hom.hom = y := by
        rw [Category.assoc, ← Grp.comp_hom_hom, ψ.inv_hom_id, Grp.id_hom_hom,
          Category.comp_id]
      rw [h2, hy] at h
      exact mul_left_cancel (mul_right_cancel h)
  obtain ⟨tB, htB⟩ := SubgroupFunctor.mem_range.mp htmem
  -- A maximal torus of `A` inside `B` through `tB`.
  obtain ⟨T₀, f₀, y₀, hT₀, hy₀⟩ := exists_maximalTorus_through_point hb tB
    (by rw [htB]; exact hss)
  -- The centralizer `c : C ⟶ B` of `tB`.
  obtain ⟨C, c, hrep, hcc⟩ := B.pointCentralizer_isClosedRepresentable tB
  have : IsAffineHom C.X.hom := hcc.isAffineHom
  have : IsClosedImmersion c.hom.hom.left := hcc
  have hcmono : Mono c.hom.hom := hrep.1
  have : LocallyOfFiniteType C.X.hom := by
    have : LocallyOfFiniteType (c.hom.hom.left ≫ B.X.hom) := inferInstance
    simpa only [Over.w] using this
  have : Smooth C.X.hom := affineCartierSmooth K C inferInstance inferInstance
  -- `eB` fixes `tB` and restricts to an automorphism of `C`.
  have heBt : tB ≫ eB.hom.hom.hom = tB := by
    apply (cancel_mono b.hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, heB, Grp.comp_hom_hom, ← Category.assoc, htB]
    exact hτt
  have heBt' : tB ≫ eB.symm.hom.hom.hom = tB := by
    conv_lhs => rw [← heBt]
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.symm_hom, eB.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  let a₁ : C ⟶ C := hrep.liftOfLE (c ≫ eB.hom)
    (range_comp_le_pointCentralizer tB hrep eB heBt)
  let a₂ : C ⟶ C := hrep.liftOfLE (c ≫ eB.symm.hom)
    (range_comp_le_pointCentralizer tB hrep eB.symm heBt')
  have ha₁ : a₁ ≫ c = c ≫ eB.hom := hrep.liftOfLE_comp _ _
  have ha₂ : a₂ ≫ c = c ≫ eB.inv := hrep.liftOfLE_comp _ _
  let eC : C ≅ C :=
    { hom := a₁
      inv := a₂
      hom_inv_id := cancel_of_mono c hcmono (by
        rw [Category.assoc, ha₂, ← Category.assoc, ha₁, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp])
      inv_hom_id := cancel_of_mono c hcmono (by
        rw [Category.assoc, ha₁, ← Category.assoc, ha₂, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]) }
  -- The identity component `C⁰` of the centralizer and the restriction `α` of `τ` to it.
  let incl := identityComponentι C
  let J : identityComponent C ⟶ A := incl ≫ c ≫ b
  have hJclosed : IsClosedSubgroup J :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp
      (hcc.comp hb.isClosedSubgroup)
  have : IsClosedImmersion J.hom.hom.left := hJclosed
  have hJmono : Mono J.hom.hom := Over.mono_of_mono_left _
  let eC₀ := IdentityComponent.mapIso eC
  have heC₀ : eC₀.hom ≫ J = J ≫ τ.hom := by
    simp only [J, eC₀]
    rw [← Category.assoc, IdentityComponent.mapIso_hom_identityComponentι, Category.assoc,
      ← Category.assoc eC.hom, ha₁, Category.assoc, heB]
    rfl
  have hJinner : J ≫ (A.innerIso t).hom = J := by
    refine hom_ext_points fun T x => ?_
    have hw : (x ≫ incl.hom.hom) ≫ c.hom.hom ∈ (B.pointCentralizer tB).carrier T := by
      rw [← hrep.2]
      exact SubgroupFunctor.mem_range.mpr ⟨x ≫ incl.hom.hom, rfl⟩
    rw [mem_pointCentralizer] at hw
    have hw' := congrArg (fun z => z ≫ b.hom.hom) hw
    simp only [MonObj.mul_comp, Category.assoc, htB] at hw'
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
      ← comp_eq_constantPoint (toUnit T) t]
    simp only [J, Grp.comp_hom_hom]
    rw [← hw', mul_inv_cancel_right]
  let α : Aut (identityComponent C) := Aut.of eC₀
  have hαm : α ^ m = 1 := by
    apply Aut.ext
    apply Iso.ext
    apply cancel_of_mono J hJmono
    rw [aut_pow_asIso, iterate_trans_hom_comp J eC₀ τ heC₀ m, hτm, hJinner]
    simp
  -- A maximal torus of `C⁰` stable under `α`.
  have : Mono (incl ≫ c).hom.hom := by
    have : IsClosedImmersion (incl ≫ c).hom.hom.left :=
      (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hcc
    exact Over.mono_of_mono_left _
  have hsol : IsSolvableGroupScheme (identityComponent C) :=
    hb.isSolvableGroupScheme.of_mono (incl ≫ c)
  obtain ⟨S, jS, β, hjS, hβ⟩ :=
    solvableFiniteOrderStableMaximalTorus K (identityComponent C) hsol α m hm hαm
  -- It is a maximal torus of `A`, since `T₀` is one inside `C⁰`.
  have hle₀ : SubgroupFunctor.range f₀ ≤ B.pointCentralizer tB := by
    intro T z hz
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    rw [mem_pointCentralizer, ← hy₀, ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp,
      mul_comm]
  let g₀ : T₀.toGrp ⟶ C := hrep.liftOfLE f₀ hle₀
  have hg₀ : g₀ ≫ c = f₀ := hrep.liftOfLE_comp _ _
  have : ConnectedSpace T₀.toGrp.X.left := IsTorus.connectedSpace hT₀.1
  let g₀' := IdentityComponent.factor C g₀
  have hg₀' : g₀' ≫ J = f₀ ≫ b := by
    simp only [J, g₀', incl]
    rw [IdentityComponent.factor_identityComponentι_assoc, ← Category.assoc, hg₀]
  have hconj : MaximalToriAreConjugate (identityComponent C) :=
    solvableMaximalTorusConjugacy K (identityComponent C) hsol
  have hmax : IsMaximalTorus (jS ≫ J) :=
    hconj.isMaximalTorus_comp J hJclosed hjS ⟨T₀, g₀', hg₀' ▸ hT₀⟩
  obtain ⟨dS, hdS, -⟩ :=
    exists_aut_of_comp_eq jS hjS.2.1 α (CommGroupScheme.groupHom β) hβ hm hαm
  refine ⟨B, S, b, jS ≫ J, ⟨hb, hmax, jS ≫ incl ≫ c, by simp only [J, Category.assoc]⟩, eB,
    dS.asIso, heB.symm, ?_⟩
  have hfin : (jS ≫ J) ≫ τ.hom = CommGroupScheme.groupHom β ≫ jS ≫ J :=
    calc (jS ≫ J) ≫ τ.hom = jS ≫ eC₀.hom ≫ J := by rw [Category.assoc, ← heC₀]
      _ = (CommGroupScheme.groupHom β ≫ jS) ≫ J := by rw [hβ, Category.assoc]
      _ = _ := Category.assoc _ _ _
  rw [hdS]
  exact hfin

end Langlands.GroupScheme
