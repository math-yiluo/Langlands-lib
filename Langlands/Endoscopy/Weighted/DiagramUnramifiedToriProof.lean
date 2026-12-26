import Langlands.Endoscopy.Weighted.DiagramUnramifiedTori
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorusProof
import Langlands.Endoscopy.Weighted.DiagramIntegralTransportProof
import Langlands.Endoscopy.Weighted.DiagramWeylCorrectionProof
import Langlands.Endoscopy.Weighted.DiagramConjugateTorusProof
import Langlands.Endoscopy.Weighted.DiagramQuotientDescentProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.Geometry

/-! # Proof of `DiagramUnramifiedToriStatement`

The construction of the integral pair follows Waldspurger's proof of §5.9(ii)
through equation (2) in the manuscript of 15 May 2006. It starts with a torus `T♭`
through the torsion point and an integral transporter `h` to the reference torus.
The Frobenius twist of this transporter determines the correction used to construct
the other torus `T₀`. The two geometric identifications then give a rational quotient
`T₀ ⟶ T♭` by Galois descent.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField Langlands.Geometry.Building
open LocalGalois.Separable

universe u

namespace DiagramUnramifiedToriProof

open DiagramQuotientDescentProof (affinePointsTarget_comp affinePointsTarget_smul
  baseChangeCoeffEquiv_symm_eq_sectionOver)

/-- Smooth closed embeddings with the same geometric points represent the same subgroup. -/
theorem existsUnique_iso_of_range_eq {K : Type u} [Field K] [IsAlgClosed K]
    {D H M : GroupScheme (Spec (CommRingCat.of K))} [Smooth D.X.hom] [Smooth H.X.hom]
    {i : D ⟶ M} {j : H ⟶ M} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (h : (rationalPoints.map i).range = (rationalPoints.map j).range) :
    ∃! q : D ≅ H, q.hom ≫ j = i := by
  have ri : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have rj : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have he := (ri.eq_iff_algClosed_points_of_smooth rj hi hj).mpr h
  have ri' : (SubgroupFunctor.range j).IsRepresentedBy i := ⟨hi.mono_overHom, he⟩
  have hq := ri'.isoOfIsRepresentedBy_hom_comp rj
  exact ⟨ri'.isoOfIsRepresentedBy rj, hq, fun _ hq' => Iso.ext (rj.hom_ext (hq'.trans hq.symm))⟩

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M D H : GroupScheme (Spec (CommRingCat.of F))}

/-- The pullback comparison identifies the two point images of an embedding. -/
theorem mem_range_baseChange (h : D ⟶ M) (x : rationalPoints (baseChanged F K M)) :
    x ∈ (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map h)).range ↔
      baseChangeCoeffEquiv F K M x ∈ (D.affinePointsTarget h (CommAlgCat.of F K)).range :=
  DiagramConjugateTorus.mem_range_baseChange_iff h x

/-- Conjugation of point images transports to the rational points of the base changes. -/
theorem conjugate_range (h : D ⟶ M) (f : H ⟶ M)
    (y : M.affinePoints (CommAlgCat.of F K))
    (hy : (H.affinePointsTarget f (CommAlgCat.of F K)).range =
      (D.affinePointsTarget h (CommAlgCat.of F K)).range.map (MulAut.conj y).toMonoidHom) :
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    (rationalPoints.map (B.map h ≫
      ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm y)).hom)).range =
        (rationalPoints.map (B.map f)).range := by
  intro B
  rw [rationalPoints_range_comp_innerIso]
  ext x
  rw [Subgroup.mem_map_equiv, mem_range_baseChange h, mem_range_baseChange f, hy,
    Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- Two maximal tori whose geometric points are conjugate by `g` are identified over an
algebraically closed field by an isomorphism induced by conjugation by `g`. -/
theorem exists_conjugatesTori [IsAlgClosed K] {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ M) (j₀ : T₀.toGrp ⟶ M) (hj : IsMaximalTorus j) (hj₀ : IsMaximalTorus j₀)
    (g : M.affinePoints (CommAlgCat.of F K))
    (h : (affinePointsTarget T.toGrp j (CommAlgCat.of F K)).range.map
        (MulAut.conj g).toMonoidHom = (affinePointsTarget T₀.toGrp j₀ (CommAlgCat.of F K)).range) :
    ∃ c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₀,
      GeometricLie.ConjugatesTori K j j₀ g c := by
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  have : Smooth T.toGrp.X.hom := GroupScheme.IsTorus.smooth hj.1
  have : Smooth T₀.toGrp.X.hom := GroupScheme.IsTorus.smooth hj₀.1
  have : Smooth (baseChanged F K T.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd T.toGrp.X.hom b))
  have : Smooth (baseChanged F K T₀.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd T₀.toGrp.X.hom b))
  let w := (baseChangeCoeffEquiv F K M).symm g
  obtain ⟨q, hq, -⟩ := existsUnique_iso_of_range_eq
    ((hj.2.1.baseChange b).comp_iso ((baseChanged F K M).innerIso w))
    (hj₀.2.1.baseChange b) (conjugate_range j j₀ g h.symm)
  let c : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj T₀ :=
    { hom := Additive.ofMul q.hom
      inv := Additive.ofMul q.inv
      hom_inv_id := congrArg Additive.ofMul q.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul q.inv_hom_id }
  refine ⟨c, ?_⟩
  change q.hom ≫ B.map j₀ = B.map j ≫ ((B.obj M).innerIso (GeometricLie.sectionOver K g)).hom
  rw [← baseChangeCoeffEquiv_symm_eq_sectionOver]
  exact hq


/-- If `y` conjugates `V` onto `W` and an automorphism `σ` preserves both subgroups, then the
twisted element `σ(y) y⁻¹` normalizes `W`. -/
theorem map_conj_smul_mul_inv {Γ X : Type*} [Monoid Γ] [Group X] [MulDistribMulAction Γ X]
    (σ : Γ) {V W : Subgroup X} (y : X)
    (hV : V.map (MulDistribMulAction.toMonoidHom X σ) = V)
    (hW : W.map (MulDistribMulAction.toMonoidHom X σ) = W)
    (h : V.map (MulAut.conj y).toMonoidHom = W) :
    W.map (MulAut.conj ((σ • y) * y⁻¹)).toMonoidHom = W := by
  have hmul : (MulAut.conj ((σ • y) * y⁻¹)).toMonoidHom =
      (MulAut.conj (σ • y)).toMonoidHom.comp (MulAut.conj y⁻¹).toMonoidHom := by
    ext v
    simp [mul_assoc]
  have hc : (MulAut.conj (σ • y)).toMonoidHom.comp (MulDistribMulAction.toMonoidHom X σ) =
      (MulDistribMulAction.toMonoidHom X σ).comp (MulAut.conj y).toMonoidHom := by
    ext v
    simp [smul_mul', smul_inv']
  have hinv : W.map (MulAut.conj y⁻¹).toMonoidHom = V := by
    rw [← h, Subgroup.map_map]
    convert Subgroup.map_id V
    ext v
    simp [mul_assoc]
  rw [hmul, ← Subgroup.map_map, hinv]
  conv_lhs => rw [← hV]
  rw [Subgroup.map_map, hc, ← Subgroup.map_map, h, hW]

section Galois

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The image of a homomorphism on geometric points is stable under Galois conjugation. -/
theorem map_smul_range {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (σ : K ≃ₐ[F] K) :
    (G.affinePointsTarget f (CommAlgCat.of F K)).range.map
        (MulDistribMulAction.toMonoidHom _ σ) =
      (G.affinePointsTarget f (CommAlgCat.of F K)).range := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨σ • y, affinePointsTarget_smul f σ y⟩
  · rintro ⟨y, rfl⟩
    refine ⟨_, ⟨σ⁻¹ • y, rfl⟩, ?_⟩
    rw [MulDistribMulAction.toMonoidHom_apply, ← affinePointsTarget_smul, smul_inv_smul]

end Galois

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A homomorphism of integral models carries unramified integral points to unramified integral
points. -/
theorem affinePointsTarget_mem_unramifiedUnit {G D : GroupScheme (Spec (CommRingCat.of F))}
    {i : D ⟶ G} (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i)
    {d : D.affinePoints (CommAlgCat.of F (SeparableClosure F))} (hd : d ∈ unramifiedUnit N) :
    D.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F)) d ∈ unramifiedUnit M := by
  obtain ⟨c, hc⟩ := (mem_unramifiedUnit_iff N d).mp hd
  rw [mem_unramifiedUnit_iff, N.genericPointMulEquiv_naturality (SeparableClosure F) e d]
  exact ⟨c ≫ e.hom.hom.hom, by rw [hc, Lie.affineMap_comp_grpHom]⟩

/-- Inertia fixes the geometric points coming from the maximal unramified extension. -/
theorem inertia_smul_affinePointMap {G : GroupScheme (Spec (CommRingCat.of F))}
    (τ : separableInertia F) (z : G.affinePoints (CommAlgCat.of F (inertiaFixedField F))) :
    τ.val • G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val) z =
      G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val) z := by
  change G.affinePointMap (CommAlgCat.ofHom τ.val.toAlgHom) (G.affinePointMap _ z) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
  congr 2
  apply CommAlgCat.hom_ext
  ext w
  simpa using (mem_inertiaFixedField_iff F w).mp w.property τ.val τ.property

/-- Inertia fixes every unramified integral point. -/
theorem inertia_smul_eq_of_mem_unramifiedUnit {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) (τ : separableInertia F)
    {x : G.affinePoints (CommAlgCat.of F (SeparableClosure F))} (hx : x ∈ unramifiedUnit M) :
    τ.val • x = x := by
  obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.mp hx
  exact inertia_smul_affinePointMap τ _

end Local

/-- The construction of the integral pair from the five intermediate statements. -/
theorem diagramUnramifiedTori_of (hE : DiagramEpsilonTorusStatement.{u})
    (hT : DiagramIntegralTransportStatement.{u}) (hW : DiagramWeylCorrectionStatement.{u})
    (hC : DiagramConjugateTorusStatement.{u}) (hQ : DiagramQuotientDescentStatement.{u}) :
    DiagramUnramifiedToriStatement.{u} := by
  intro F _ _ _ _ _ D ε hε htors hcen
  obtain ⟨adj, acts, extendsAdj, tame, E, k, ME, neutral, redE, modelE, B, b, MB, splitB, maxB,
    modelBE, modelB, unrB, e, unitE, tameE, epsilon⟩ := hE D.redH D.N D.redN ε hε htors hcen
  obtain ⟨MH, redMH, integralH, rationalH, unramifiedH, transport⟩ :=
    hT D.j D.l D.coverH D.N D.redN
  obtain ⟨⟨h, unitH, hBU⟩, -⟩ := transport B D.U (b ≫ k) D.u maxB D.maxU MB D.W modelB.1
    ⟨modelB.2.1.choose⟩ D.modelU.1 ⟨D.modelU.2.1.choose⟩
  let h' := D.Hsc.affinePointsTarget (D.l ≫ D.j) (CommAlgCat.of F (SeparableClosure F)) h
  obtain ⟨d, conjH⟩ := exists_conjugatesTori (b ≫ k) D.u maxB D.maxU h' hBU
  have hnorm : (affinePointsTarget D.U.toGrp D.u (CommAlgCat.of F (SeparableClosure F))).range.map
      (MulAut.conj ((diagramFrobenius F • h') * h'⁻¹)).toMonoidHom = (affinePointsTarget D.U.toGrp D.u (CommAlgCat.of F (SeparableClosure F))).range :=
    map_conj_smul_mul_inv (diagramFrobenius F) h' (map_smul_range _ _) (map_smul_range _ _) hBU
  let v := D.p ≫ D.i ≫ D.incl
  have redC : IsConnectedReductive D.C :=
    D.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  obtain ⟨a, ha, hn, hfrob⟩ := hW (G := D.G) (H := D.H) redC D.L D.redL D.r v D.t D.u D.maxR
    D.maxT D.P D.modelR (diagramExtensionPoints D.ξ) D.weyl h' hnorm
  let g := D.C.affinePointsTarget v (CommAlgCat.of F (SeparableClosure F)) a
  have unitG : g ∈ unramifiedUnit D.M :=
    affinePointsTarget_mem_unramifiedUnit D.M D.L D.integral.some ha
  have hfix : D.G.affinePointsTarget D.θ.asIso.hom (CommAlgCat.of F (SeparableClosure F)) g = g := by
    have hv : v ≫ D.θ.asIso.hom = v := by
      simp only [v, Category.assoc, D.neutral.comp_eq]
    exact (affinePointsTarget_comp (K := SeparableClosure F) v D.θ.asIso.hom a).symm.trans
      (congrArg (fun φ => D.C.affinePointsTarget φ (CommAlgCat.of F (SeparableClosure F)) a) hv)
  obtain ⟨S, s, MS, c, maxS, modelS, unrS, conjG, hβ⟩ :=
    hC D.redG D.M D.redM D.T D.t D.maxT D.Q D.modelT g unitG hn
  obtain ⟨β, restrictβ⟩ := hβ D.θ D.α D.restrict hfix
  have hinert : ∀ τ : separableInertia F, τ.val • g = g ∧ τ.val • h' = h' ∧
      ∀ x, τ.val • diagramExtensionPoints D.ξ x = diagramExtensionPoints D.ξ (τ.val • x) := by
    intro τ
    refine ⟨?_, ?_, D.inertia τ⟩
    · exact (affinePointsTarget_smul v τ.val a).symm.trans
        (congrArg _ (inertia_smul_eq_of_mem_unramifiedUnit D.L τ ha))
    · exact (affinePointsTarget_smul (D.l ≫ D.j) τ.val h).symm.trans
        (congrArg _ (inertia_smul_eq_of_mem_unramifiedUnit MH τ unitH))
  obtain ⟨π, compare, quotient⟩ := hQ s D.t (b ≫ k) D.u maxS D.maxT maxB D.maxU g h' c d
    conjG conjH D.θ D.α β hfix D.restrict restrictβ D.ξ D.quotient hinert hfrob
  refine ⟨?_⟩
  refine {
    adj := adj, acts := acts, extendsAdj := extendsAdj, tame := tame, E := E, k := k,
    neutral := neutral, redE := redE, ME := ME, modelE := modelE, B := B, b := b,
    splitB := splitB, maxB := maxB, MB := MB, modelBE := modelBE, modelB := modelB,
    unrB := unrB, e := e, unitE := unitE, tameE := tameE, epsilon := epsilon, MH := MH,
    redMH := redMH, integralH := integralH, rationalH := rationalH,
    unramifiedH := unramifiedH, h := h, unitH := unitH, d := d, conjH := conjH, S := S, s := s,
    maxS := maxS, MS := MS, modelS := modelS, unrS := unrS, g₀ := a, unitC := ha,
    unitG := unitG, c := c, conjG := conjG, β := β, restrict := restrictβ, π := π,
    compare := ?_, quotient := quotient }
  -- A direct `exact compare` times out while unifying the implicit objects of the composite.
  convert compare using 2

end DiagramUnramifiedToriProof

/-- An unramified diagram admits the two rational tori with their integral models
and a descended quotient compatible with the geometric comparison. -/
theorem diagramUnramifiedTori : DiagramUnramifiedToriStatement.{u} :=
  DiagramUnramifiedToriProof.diagramUnramifiedTori_of diagramEpsilonTorus
    diagramIntegralTransport diagramWeylCorrection diagramConjugateTorus diagramQuotientDescent

end Langlands.Endoscopy.Weighted
