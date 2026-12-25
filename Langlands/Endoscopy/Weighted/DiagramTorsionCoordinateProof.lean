import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinate
import Langlands.Endoscopy.Weighted.DiagramTorsionLiftProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Endoscopy.Weighted.UnramifiedTwistAlignmentProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof

/-! # Proof of the integral torsion coordinate of the diagram

The Galois cocycle of a `DiagramCentralCocycle` is pulled back from the reference torus `T`
to the torus `S` of an integral pair through the conjugation `c`. The twisted equation for the
specified point `e` follows from the rationality of `ε`, and `diagramTorsionLift` lifts `e`
to `ρ`. The transform `ν = c(ρ)` and the integral coordinate are then obtained from the
conjugation identities, the unramified models and `unramifiedUnitLang`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable

universe u

namespace DiagramTorsionCoordinate

section Extension

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

theorem ext_apply {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints f x =
      baseChangeCoeffEquiv F K H (rationalPoints.map f ((baseChangeCoeffEquiv F K G).symm x)) :=
  rfl

theorem ext_comp {G H L : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (g : baseChanged F K H ⟶ baseChanged F K L)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (f ≫ g) x = diagramExtensionPoints g (diagramExtensionPoints f x) := by
  rw [ext_apply, ext_apply, ext_apply, MulEquiv.symm_apply_apply, rationalPoints.map_apply,
    rationalPoints.map_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem ext_id {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (𝟙 (baseChanged F K G)) x = x := by
  rw [ext_apply, rationalPoints.map_apply]
  simp

theorem ext_baseChange {G H : GroupScheme (Spec (CommRingCat.of F))} (φ : G ⟶ H)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints ((GroupScheme.baseChange (algebraBaseMap F K)).map φ) x =
      G.affinePointsTarget φ (CommAlgCat.of F K) x := by
  rw [ext_apply]
  have h := baseChangeCoeffEquiv_map F K φ ((baseChangeCoeffEquiv F K G).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

theorem baseChangeCoeffEquiv_eq {G : GroupScheme (Spec (CommRingCat.of F))}
    (y : rationalPoints (baseChanged F K G)) :
    baseChangeCoeffEquiv F K G y =
      Lie.affineBaseChangeEquiv F K G K (AffineWeil.sectionsCoeffEquiv K _ y) := by
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left]
  rfl

theorem baseChangeCoeffEquiv_sectionOver {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : G.affinePoints (CommAlgCat.of F K)) :
    baseChangeCoeffEquiv F K G (GeometricLie.sectionOver K g) = g := by
  rw [baseChangeCoeffEquiv_eq, GeometricLie.sectionOver, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

theorem ext_inner {G : GroupScheme (Spec (CommRingCat.of F))}
    (g x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          (GeometricLie.sectionOver K g)).hom x = g * x * g⁻¹ := by
  rw [ext_apply, rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self, map_mul,
    map_mul, map_inv, MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_sectionOver]

variable {T T' : CommGroupScheme (Spec (CommRingCat.of F))}

theorem ext_hom_inv
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
    (y : affinePoints T'.toGrp (CommAlgCat.of F K)) :
    diagramExtensionPoints (G := T.toGrp) (H := T'.toGrp) (CommGroupScheme.groupHom c.hom)
      (diagramExtensionPoints (G := T'.toGrp) (H := T.toGrp)
        (CommGroupScheme.groupHom c.inv) y) = y := by
  refine (ext_comp (K := K) (G := T'.toGrp) (H := T.toGrp) (L := T'.toGrp)
    (CommGroupScheme.groupHom c.inv) (CommGroupScheme.groupHom c.hom) y).symm.trans ?_
  have e : (CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom :
      baseChanged F K T'.toGrp ⟶ baseChanged F K T'.toGrp) = 𝟙 _ :=
    congrArg CommGroupScheme.groupHom c.inv_hom_id
  exact (congrArg (fun f => diagramExtensionPoints (G := T'.toGrp) (H := T'.toGrp) f y) e).trans
    (ext_id y)

/-- The conjugation identity of `ConjugatesTori` on points over `K`. -/
theorem conjugatesTori_apply {M : GroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ M} {j₀ : T'.toGrp ⟶ M} {g : M.affinePoints (CommAlgCat.of F K)}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'}
    (h : GeometricLie.ConjugatesTori K j j₀ g c) (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T'.toGrp j₀ (CommAlgCat.of F K)
        (diagramExtensionPoints (G := T.toGrp) (H := T'.toGrp)
          (CommGroupScheme.groupHom c.hom) x) =
      g * affinePointsTarget T.toGrp j (CommAlgCat.of F K) x * g⁻¹ := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  have e : diagramExtensionPoints (G := T.toGrp) (H := M)
      (CommGroupScheme.groupHom c.hom ≫ B.map j₀) x =
      diagramExtensionPoints (G := T.toGrp) (H := M)
        (B.map j ≫ ((B.obj M).innerIso (GeometricLie.sectionOver K g)).hom) x :=
    congrArg (fun f => diagramExtensionPoints (G := T.toGrp) (H := M) f x) h
  have e1 := ext_comp (K := K) (G := T.toGrp) (H := T'.toGrp) (L := M)
    (CommGroupScheme.groupHom c.hom) (B.map j₀) x
  have e2 := ext_comp (K := K) (G := T.toGrp) (H := M) (L := M)
    (B.map j) ((B.obj M).innerIso (GeometricLie.sectionOver K g)).hom x
  rw [ext_baseChange] at e1
  rw [ext_baseChange, ext_inner] at e2
  exact e1.symm.trans (e.trans e2)

end Extension

section Groups

/-- Group homomorphisms preserve torsion of order prime to `p`. -/
theorem torsion_map {G H : Type*} [Group G] [Group H] (f : G →* H) {p : ℕ} {x : G}
    (hx : DiagramTorsion p x) : DiagramTorsion p (f x) := by
  obtain ⟨n, hn, hpn, hxn⟩ := hx
  exact ⟨n, hn, hpn, by rw [← map_pow, hxn, map_one]⟩

end Groups

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "A" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- A Galois-fixed geometric point of a connected reductive group is rational. -/
theorem exists_rational (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (w : G.affinePoints A) (hw : ∀ σ : Γ, σ • w = w) :
    ∃ y, twistRationalMap F G y = w := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨z, hz⟩ :=
    (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G w).mpr hw
  obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  exact ⟨y, hz⟩

/-- Integral points of a reductive model are the rational points with integral image. -/
theorem mem_integralPoints_iff (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (y : rationalPoints G) :
    y ∈ M.integralPoints ↔ twistRationalMap F G y ∈ unramifiedUnit M := by
  obtain ⟨_, hs⟩ := unramifiedUnitLang F
  rw [(hs G hG M hM).1]
  rfl

/-- Construction of the `DiagramTorsionPoint` for one integral pair. -/
theorem exists_point {D : DiagramReference F} (Z : DiagramCentralCocycle D)
    {ε : D.H.affinePoints A} (hε : Z.RationalH ε) (P : DiagramIntegralPair D ε) :
    Nonempty (DiagramTorsionPoint Z P) := by
  classical
  let sP := affinePointsTarget P.S.toGrp P.s A
  let tD := affinePointsTarget D.T.toGrp D.t A
  let uD := affinePointsTarget D.U.toGrp D.u A
  let bk := affinePointsTarget P.B.toGrp (P.b ≫ P.k) A
  let πP := affinePointsTarget P.S.toGrp P.π A
  let cP := diagramExtensionPoints (G := P.S.toGrp) (H := D.T.toGrp)
    (CommGroupScheme.groupHom P.c.hom)
  let cI := diagramExtensionPoints (G := D.T.toGrp) (H := P.S.toGrp)
    (CommGroupScheme.groupHom P.c.inv)
  let dP := diagramExtensionPoints (G := P.B.toGrp) (H := D.U.toGrp)
    (CommGroupScheme.groupHom P.d.hom)
  let dI := diagramExtensionPoints (G := D.U.toGrp) (H := P.B.toGrp)
    (CommGroupScheme.groupHom P.d.inv)
  let ξP := diagramExtensionPoints D.ξ
  let g := D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) A P.g₀
  let h := D.Hsc.affinePointsTarget (D.l ≫ D.j) A P.h
  have hconjG (x) : tD (cP x) = g * sP x * g⁻¹ := conjugatesTori_apply P.conjG x
  have hconjH (y) : uD (dP y) = h * bk y * h⁻¹ := conjugatesTori_apply P.conjH y
  have hcI (y) : cP (cI y) = y := ext_hom_inv P.c y
  have hdI (y) : dP (dI y) = y := ext_hom_inv P.d y
  have hπ (x) : πP x = dI (ξP (cP x)) := by
    have e : diagramExtensionPoints (G := P.S.toGrp) (H := P.B.toGrp)
        ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map P.π) x =
        diagramExtensionPoints (G := P.S.toGrp) (H := P.B.toGrp)
          (CommGroupScheme.groupHom P.c.hom ≫ D.ξ ≫ CommGroupScheme.groupHom P.d.inv) x :=
      congrArg (fun f => diagramExtensionPoints (G := P.S.toGrp) (H := P.B.toGrp) f x) P.compare
    have e1 := ext_comp (G := P.S.toGrp) (H := D.T.toGrp) (L := P.B.toGrp)
      (CommGroupScheme.groupHom P.c.hom) (D.ξ ≫ CommGroupScheme.groupHom P.d.inv) x
    have e2 := ext_comp (G := D.T.toGrp) (H := D.U.toGrp) (L := P.B.toGrp)
      D.ξ (CommGroupScheme.groupHom P.d.inv) (cP x)
    rw [ext_baseChange] at e
    exact e.trans (e1.trans e2)
  have sinj : Function.Injective sP := UnramifiedTwistAlignment.injective P.s P.maxS.2.1
  have bkinj : Function.Injective bk := UnramifiedTwistAlignment.injective _ P.maxB.2.1
  have hsP (σ : Γ) (a) : sP (σ • a) = σ • sP a := UnramifiedTwistAlignment.equivariant P.s σ a
  have htD (σ : Γ) (a) : tD (σ • a) = σ • tD a := UnramifiedTwistAlignment.equivariant D.t σ a
  have hbk (σ : Γ) (a) : bk (σ • a) = σ • bk a :=
    UnramifiedTwistAlignment.equivariant (P.b ≫ P.k) σ a
  -- The cocycle pulled back to `S`.
  let zS : Γ → affinePoints P.S.toGrp A := fun σ => cI (Z.z.val σ)
  have hsz (σ : Γ) : sP (zS σ) = tD (Z.z.val σ) := by
    have e := hconjG (zS σ)
    rw [hcI, eq_mul_inv_iff_mul_eq, ← Subgroup.mem_center_iff.mp (Z.center σ) g] at e
    exact (mul_left_cancel e).symm
  have hcoc (σ τ : Γ) : zS (σ * τ) = zS σ * σ • zS τ := by
    apply sinj
    rw [map_mul, hsP, hsz, hsz, hsz, Z.z.property, map_mul, htD]
  let zS' : TwistedConjugacy.Cocycle Γ (affinePoints P.S.toGrp A) := ⟨zS, hcoc⟩
  -- Its image in `B` and the twisted equation for `e`.
  have hbz (w : affinePoints D.U.toGrp A) (hw : uD w ∈ Subgroup.center (D.H.affinePoints A)) :
      bk (dI w) = uD w := by
    have e := hconjH (dI w)
    rw [hdI, eq_mul_inv_iff_mul_eq, ← Subgroup.mem_center_iff.mp hw h] at e
    exact (mul_left_cancel e).symm
  have hπz (σ : Γ) : bk (πP (zS σ)) = uD (ξP (Z.z.val σ)) := by
    rw [hπ, hcI]
    exact hbz _ (Z.centerH σ)
  have hε' : bk P.e = _ := P.epsilon
  have he (σ : Γ) : σ • P.e = πP (zS σ) * P.e := by
    apply bkinj
    rw [hbk, map_mul, hπz, hε']
    exact hε σ
  -- The lift on `S`.
  obtain ⟨ρ, hρu, hρt, hρπ, hρσ⟩ := diagramTorsionLift F P.S P.B P.maxS.1 P.maxB.1 P.MS
    P.modelS.1 P.β P.π P.quotient.1 P.quotient.2 zS' (Z.continuous.comp cI)
    (fun i => by
      change cI (Z.z.val i.val) = 1
      rw [Z.unramified i, map_one])
    (fun σ => torsion_map cI (Z.tame σ)) P.e P.tameE he
  have hρπ' : πP ρ = P.e := hρπ
  have hρσ' (σ : Γ) : σ • ρ = zS σ * ρ := hρσ σ
  have hsρ : sP ρ ∈ unramifiedUnit D.M := by
    have h' : ρ ∈ (unramifiedUnit D.M).comap sP := P.modelS.2.2.2 ▸ hρu
    exact h'
  have hrat (σ : Γ) : σ • sP ρ = tD (Z.z.val σ) * sP ρ := by
    rw [← hsP, hρσ', map_mul, hsz]
  refine ⟨{
    ρ := ρ
    unit := hρu
    tame := hρt
    lift := hρπ
    rational := hrat
    ν := cP ρ
    transform := rfl
    unitν := ?_
    tameν := torsion_map cP hρt
    image := ?_
    integral := ?_ }⟩
  · rw [D.modelT.2.2.2, Subgroup.mem_comap]
    show tD (cP ρ) ∈ unramifiedUnit D.M
    rw [hconjG]
    exact (unramifiedUnit D.M).mul_mem ((unramifiedUnit D.M).mul_mem P.unitG hsρ)
      ((unramifiedUnit D.M).inv_mem P.unitG)
  · show ξP (cP ρ) = dP P.e
    rw [← hρπ', hπ, hdI]
  · intro x hx hxr
    have hfix (σ : Γ) : σ • (sP ρ * x⁻¹) = sP ρ * x⁻¹ := by
      have hc (a : D.G.affinePoints A) : tD (Z.z.val σ) * a = a * tD (Z.z.val σ) :=
        (Subgroup.mem_center_iff.mp (Z.center σ) a).symm
      rw [smul_mul', smul_inv', hrat σ, hxr σ, hc (sP ρ), hc x, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    obtain ⟨y, hy⟩ := exists_rational D.G D.redG (sP ρ * x⁻¹) hfix
    refine ⟨y, (mem_integralPoints_iff D.G D.redG D.M D.redM y).mpr ?_, ?_⟩
    · rw [hy]
      exact (unramifiedUnit D.M).mul_mem hsρ ((unramifiedUnit D.M).inv_mem hx)
    · rw [hy, inv_mul_cancel_right]

end Main

end DiagramTorsionCoordinate

/-- **The integral torsion coordinate of the diagram.** Proof of
`DiagramTorsionCoordinateStatement`. -/
theorem diagramTorsionCoordinate : DiagramTorsionCoordinateStatement.{u} := by
  intro F _ _ _ _ _ D Z ε hε P
  exact DiagramTorsionCoordinate.exists_point Z hε P

end Langlands.Endoscopy.Weighted
