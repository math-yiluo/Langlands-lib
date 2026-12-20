import Langlands.GroupScheme.Loop.CameralConjugation
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.ToralEquivarianceProof

/-! # Diagonalization of cameral frames over regular geometric points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop.CameralFrameMap

open Langlands.GroupScheme.Lie ToralTwist

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {C : Type u} [CommRing C] [Algebra k C]
  {c d : T ⟶ A.base.bundle} {E : Evaluation A K.centralizer}
  (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))

/-- A lift in split Cartan coordinates together with its diagonalizing element. -/
structure Diagonalization (p : SplitPinning G) (e : RootPairing.Equiv p.rootDatum P)
    (ε : toralBase k p.rootDatum ⟶ vectorScheme G)
    (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
    (r : Frame A (.id ρ) c) where
  x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C
  g : Lie.AffinePoints G C
  coords : Coordinates (e := e) i r x
  regular : Diagonalizes (p := p) ε x g

variable {K i} {C' : Type u} [CommRing C'] [Algebra k C']
  {i' : (Over.map f).obj R ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C'))}
  {r : Frame A (.id ρ) c}

theorem Coordinates.restrict {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    (hx : Coordinates (e := e) i r x) (l : R ⟶ T) (φ : C →ₐ[k] C')
    (hl : (Over.map f).map l ≫ i.hom = i'.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op) :
    Coordinates (e := e) i' (r.restrict l rfl) (φ.comp x) := by
  change ((Over.mapPullbackAdj f).homEquiv R _).symm (l ≫ r.x) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left_symm, Category.assoc, hx, ← Category.assoc, hl,
    Category.assoc, ← Functor.map_comp]
  rfl

theorem Diagonalizes.map {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    {g : Lie.AffinePoints G C} (hg : Diagonalizes (p := p) ε x g) (φ : C →ₐ[k] C') :
    Diagonalizes (p := p) ε (φ.comp x) (Lie.affineMap G φ g) := by
  obtain ⟨hu, ξ, hξ, hg⟩ := hg
  refine ⟨hu.map φ, _, Chevalley.tangent_map p hξ φ, ?_⟩
  rw [← Chevalley.vector_map, ← adjoint_naturality]
  refine (Lie.vectorPoints_naturality G φ (G.adjoint C g (toralVector p ξ))).trans ?_
  rw [hg,
    ← Category.assoc, ← Functor.map_comp]
  rfl

private theorem lift_regular (r : Frame A (.id ρ) c) (hc : c.left ⁻¹ᵁ A.regular = ⊤) :
    (((Over.mapPullbackAdj f).homEquiv T _).symm r.x).left ⁻¹ᵁ toralRegularSource k P = ⊤ := by
  have hcov := r.covers
  rw [← hcov, A.regular_chart] at hc
  have hf : (r.x ≫ (Over.pullback f).map (toralCover k P)).left ≫ pullback.fst _ _ =
      (r.x.left ≫ pullback.fst _ _) ≫ (toralCover k P).left := by
    change (r.x.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
  rw [hf, Scheme.Hom.comp_preimage] at hc
  exact hc

theorem Coordinates.isUnit {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    (hx : Coordinates (e := e) i r x) (hc : c.left ⁻¹ᵁ A.regular = ⊤) :
    IsUnit (x (rootDiscriminant k p.rootDatum).val) := by
  have hr := lift_regular r hc
  have ht := (toralEquivariance k _ _ _ _ _ _ _ _ e).2.2.2.2
  unfold Coordinates at hx
  rw [← ht, ← Scheme.Hom.comp_preimage, ← Over.comp_left, hx, Over.comp_left,
    Scheme.Hom.comp_preimage] at hr
  have h := congrArg (fun o => i.inv.left ⁻¹ᵁ o) hr
  dsimp only at h
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
    Scheme.Hom.id_preimage, Scheme.Hom.preimage_top] at h
  change PrimeSpectrum.basicOpen (x (rootDiscriminant k p.rootDatum).val) = ⊤ at h
  simpa only [iSup_singleton, Ideal.span_singleton_eq_top, h, true_iff] using
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff' (s := {x (rootDiscriminant k p.rootDatum).val}))

theorem exists_coordinates (i : (Over.map f).obj T ≅
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C))) (r : Frame A (.id ρ) c)
    (e : RootPairing.Equiv p.rootDatum P) :
    ∃ x, Coordinates (e := e) i r x := by
  let u := ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom
  obtain ⟨x, hx⟩ : ∃ x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C,
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op = i.inv ≫ u :=
    ⟨(algSpec.fullyFaithful.preimage (i.inv ≫ u)).unop.hom, algSpec.fullyFaithful.map_preimage _⟩
  refine ⟨x, ?_⟩
  unfold Coordinates
  rw [hx, Iso.hom_inv_id_assoc]

/-- Regularity of the parameter guarantees diagonalization of every frame
on a geometric test. -/
theorem diagonalization_exists (K : KostantPair p e A B V W U χ ε) (hg : GoodCharacteristic k p.base)
    {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω)))
    (r : Frame A (.id ρ) c) (hc : c.left ⁻¹ᵁ A.regular = ⊤) :
    Nonempty (Diagonalization p e ε i r) := by
  obtain ⟨x, hx⟩ := exists_coordinates i r e
  have hu := hx.isUnit hc
  obtain ⟨j, hj, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, he⟩ := (j Ω).surjective x
  have ht : IsToralTangent ξ x := he ▸ hj Ω ξ
  let a := x.comp (toralInvariants k p.rootDatum).val
  let y := toralBasePoints k p.rootDatum Ω a ≫ ε
  have hx' : Lie.vectorPoints G Ω (toralVector p ξ) ≫ χ = toralBasePoints k p.rootDatum Ω a := by
    rw [toralVector, K.isCharacteristic.toral_eq ht]
    exact ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom x).op
      (CommAlgCat.ofHom (toralInvariants k p.rootDatum).val).op).symm
  have hy : Lie.vectorPoints G Ω ((Lie.vectorPoints G Ω).symm y) ≫ χ = toralBasePoints k p.rootDatum Ω a := by
    rw [Equiv.apply_symm_apply, show y = toralBasePoints k p.rootDatum Ω a ≫ ε from rfl,
      Category.assoc, K.isKostant.1, Category.comp_id]
  obtain ⟨g, hg'⟩ := lieRegularSemisimpleProof.conjugate hg K.isCharacteristic (c := a) hu hx' hy
  exact ⟨⟨x, g, hx, hu, ξ, ht, (congrArg (Lie.vectorPoints G Ω) hg').trans
    (Equiv.apply_symm_apply _ y)⟩⟩

private def affineIso {H : CommRingCat.{u}} (Z : Over (Spec H)) [IsAffine Z.left] :
    Z ≅ (algSpec H).obj ((algΓ H).obj Z) :=
  Over.isoMk Z.left.isoSpec (by
    change Z.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso H).inv ≫ Z.hom.appTop) = Z.hom
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])

private theorem affine_projection (i : (Over.map f).obj T ≅
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C))) :
    ∃ (C' : Type u) (_ : CommRing C') (_ : Algebra k C')
      (i' : (Over.map f).obj (infinitesimal T) ≅
        (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C'))) (φ : C →ₐ[k] C'),
      (Over.map f).map (infinitesimalProj T) ≫ i.hom =
        i'.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op := by
  have : IsAffine T.left := IsAffine.of_isIso i.hom.left
  have : IsAffine ((Over.map f).obj (infinitesimal T)).left :=
    IsAffine.of_isIso (prodIsoPullback T.left dualSpec).hom
  let Z := (Over.map f).obj (infinitesimal T)
  let D := ((algΓ (CommRingCat.of k)).obj Z).unop
  let j := affineIso Z
  let u := j.inv ≫ (Over.map f).map (infinitesimalProj T) ≫ i.hom
  obtain ⟨φ, hφ⟩ : ∃ φ : C →ₐ[k] D, (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op = u :=
    ⟨(algSpec.fullyFaithful.preimage u).unop.hom, algSpec.fullyFaithful.map_preimage _⟩
  refine ⟨D, inferInstance, inferInstance, j, φ, ?_⟩
  rw [hφ]
  exact (Iso.hom_inv_id_assoc j _).symm

private theorem conjugate_thickening (hn : K.IsCameralEvaluation E)
    {r' : Frame A (.id ρ) d} (hs : r'.s = r.s)
    (a₁ : Diagonalization p e ε i r) (a₂ : Diagonalization p e ε i r')
    (y : Over.mk (infinitesimalProj T ≫ c).left ⟶ K.centralizer.X)
    (y' : Over.mk (infinitesimalProj T ≫ d).left ⟶ K.centralizer.X)
    (he : E.eval (r.restrict (infinitesimalProj T) rfl) y =
      E.eval (r'.restrict (infinitesimalProj T) rfl) y') :
    ∃ v : T ⟶ B.bundle.X, (infinitesimalProj T ≫ v) * K.groupElement y *
      (infinitesimalProj T ≫ v)⁻¹ = K.groupElement y' := by
  obtain ⟨C', _, _, j, φ, hφ⟩ := affine_projection i
  have h := conjugate_of_values hn (congrArg (ρ.F.map (infinitesimalProj T).op) hs)
    (a₁.coords.restrict _ φ hφ) (a₂.coords.restrict _ φ hφ) (a₁.regular.map φ) (a₂.regular.map φ) y y' he
  refine ⟨B.splitGroupFrame r.s (i.hom ≫ (a₂.g * a₁.g⁻¹)), ?_⟩
  rw [← B.splitGroupFrame_natural, ← Category.assoc, hφ, Category.assoc, MonObj.comp_mul _ a₂.g,
    GrpObj.comp_inv]
  exact h

set_option maxHeartbeats 2200000 in
/-- On a regular geometric test, a frame over the target parameter suffices
for conjugacy of the ambient tangent elements. -/
theorem conjugateAt_geometric (F : CameralFrameMap d c)
    (hn : K.IsCameralEvaluation E) (hE : E.IsRoot) (hg : GoodCharacteristic k p.base)
    (j : relativeKernel K.centralizer (Over.mk c.left)) {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω]
    (g : R ⟶ T) (i : (Over.map f).obj R ≅
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Ω)))
    (hc : (g ≫ c).left ⁻¹ᵁ A.regular = ⊤) (hd : (g ≫ d).left ⁻¹ᵁ A.regular = ⊤)
    (q : Frame A (.id ρ) (g ≫ d)) (hs : (F.map g rfl rfl q).s = q.s) :
    F.ConjugateAt (b := U.adjointAction) K.pair.sectionMap hE j g := by
  obtain ⟨a₁⟩ := diagonalization_exists K hg i (F.map g rfl rfl q) hc
  obtain ⟨a₂⟩ := diagonalization_exists K hg i q hd
  refine F.conjugateAt_of_evaluation (G := B.bundle) (V := U.X) (b := U.adjointAction)
    (U := R) (ε := K.pair.sectionMap) (E := E) hE j g q ?_
  intro y x he
  exact conjugate_thickening (K := K) (E := E) hn hs.symm a₁ a₂ x y he.symm

end Langlands.GroupScheme.Loop.CameralFrameMap
