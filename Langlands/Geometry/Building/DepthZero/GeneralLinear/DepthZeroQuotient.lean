import Langlands.Geometry.Building.DepthZero.GeneralLinearStatement
import Langlands.BruhatTits.IntegralModels.GeneralLinearIwahoriDepthZero
import Langlands.BruhatTits.IntegralModels.PositiveProP
import Langlands.GroupTheory.ProPKernelComparison
import Langlands.GroupTheory.SubgroupConjugation
import Langlands.GroupScheme.Rational.FiniteFieldNormalPSubgroup
import Langlands.Geometry.Building.DepthZero.GeneralLinearVertexParahoricProof
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Langlands.Geometry.Building.DepthZero.GeneralLinearChamberParahoricProof
import Langlands.Geometry.Building.DepthZero.GeneralLinear.Central
import Langlands.BruhatTits.MaximalProP.AvailableClassification
import Langlands.BruhatTits.MaximalProP.AvailableCompactOvergroup
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.Reductive.ToPseudoReductive

/-! # Depth-zero quotients of conjugates of `GL_N(𝒪[F])` in KP building data -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Geometry.Building.GeneralLinearDepthZero

open BruhatTits.IntegralModels

section Conjugation

variable {X : Type*} [Group X]

theorem mem_map_conj_iff (g : X) (H : Subgroup X) (y : X) :
    y ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- If `P = g K g⁻¹`, conjugation by `g⁻¹` identifies `P` with `K`. -/
def conjEquiv {K P : Subgroup X} {g : X} (hP : P = K.map (MulAut.conj g).toMonoidHom) :
    P ≃* K :=
  (MulEquiv.subgroupCongr hP).trans ((MulAut.conj g).subgroupMap K).symm

theorem conjEquiv_apply {K P : Subgroup X} {g : X} (hP : P = K.map (MulAut.conj g).toMonoidHom)
    (p : P) : (conjEquiv hP p : X) = g⁻¹ * p * g := by
  change (MulAut.conj g).symm (p : X) = _
  rw [MulAut.conj_symm_apply]

/-- A conjugate of an open subgroup is open. -/
theorem isOpen_map_conj [TopologicalSpace X] [IsTopologicalGroup X] {H : Subgroup X}
    (hH : IsOpen (H : Set X)) (g : X) :
    IsOpen (H.map (MulAut.conj g).toMonoidHom : Set X) := by
  have he : (H.map (MulAut.conj g).toMonoidHom : Set X) = (fun y => g⁻¹ * y * g) ⁻¹' H := by
    ext y
    exact mem_map_conj_iff g H y
  rw [he]
  exact hH.preimage (by fun_prop)

end Conjugation

/-- In `GL_N(k)` over a finite field `k`, every normal `p`-subgroup is trivial, where `p` is
the characteristic of `k`. -/
theorem generalLinear_normal_pGroup_eq_bot (k : Type u) [Field k] [Finite k] (N : ℕ)
    (H : Subgroup (GL (Fin N) k)) (hN : H.Normal) (hH : IsPGroup (ringChar k) H) : H = ⊥ := by
  let e := GeneralLinear.rationalPointsEquiv N (CommRingCat.of k)
  let : (H.comap e.toMonoidHom).Normal := hN.comap _
  have h := (isConnectedReductive_generalLinear k (Fin N)).normal_pGroup_eq_bot
    (H.comap e.toMonoidHom) (hH.comap_of_injective e.toMonoidHom e.injective)
  have hs : Function.Surjective e.toMonoidHom := e.surjective
  rw [← Subgroup.map_comap_eq_self_of_surjective hs H, h, Subgroup.map_bot]


section Datum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For data satisfying the one-group axioms, the finite reductive quotient of a facet has as
many elements as `P_x / P_{x,0+}`. -/
theorem card_finiteReductiveQuotientGroup {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (D : KPBuildingDatum G) (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData) :
    Nat.card (D.finiteReductiveQuotientGroup x hD) =
      Nat.card (D.parahoric x ⧸ D.parahoricRadical x) := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  obtain ⟨hrad, hquot, -⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hker : (D.parahoricReduction x).ker = D.parahoricRadical x :=
    (D.quotients.quotient x).ker_parahoricReduction hquot
  rw [← hker]
  exact (Nat.card_congr
    ((D.quotients.quotient x).depthZeroQuotientEquiv hrad hquot).toEquiv).symm

end Datum

section Residue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ} {H : Subgroup (GL (Fin N) 𝓀[F])}
  {g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
  {P : Subgroup (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))}

/-- On a conjugate `P = g K_H g⁻¹` of the preimage `K_H` of `H ≤ GL_N(𝓀[F])` in
`GL_N(𝒪[F])`, the residue of `g⁻¹ p g`. -/
def conjResidue (hP : P = (generalLinearReductionPreimage F N H).map (MulAut.conj g).toMonoidHom) :
    P →* H :=
  (generalLinearReductionPreimageResidue F N H).comp (conjEquiv hP).toMonoidHom

theorem conjResidue_apply
    (hP : P = (generalLinearReductionPreimage F N H).map (MulAut.conj g).toMonoidHom)
    (p : P) {u : GL (Fin N) 𝒪[F]}
    (hu : GeneralLinear.rationalPointsEquiv N (CommRingCat.of F) (g⁻¹ * (p : rationalPoints _) * g) =
      glIntegralInclusion F N u) :
    (conjResidue hP p : GL (Fin N) 𝓀[F]) = glResidueMap F N u :=
  generalLinearReductionPreimageResidue_apply (conjEquiv hP p) (by rw [conjEquiv_apply]; exact hu)

theorem conjResidue_surjective
    (hP : P = (generalLinearReductionPreimage F N H).map (MulAut.conj g).toMonoidHom) :
    Function.Surjective (conjResidue hP) :=
  (generalLinearReductionPreimageResidue_surjective H).comp (conjEquiv hP).surjective

/-- The kernel of `conjResidue` is `g K⁺ g⁻¹ ∩ P`, `K⁺` the kernel of reduction on
`GL_N(𝒪[F])`. -/
theorem conjResidue_ker
    (hP : P = (generalLinearReductionPreimage F N H).map (MulAut.conj g).toMonoidHom) :
    (conjResidue hP).ker = ((generalLinearQuotientData F N).positivePoints.map
      (MulAut.conj g).toMonoidHom).subgroupOf P := by
  ext p
  rw [MonoidHom.mem_ker, conjResidue, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    generalLinearReductionPreimageResidue_ker, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    mem_map_conj_iff, MulEquiv.coe_toMonoidHom, conjEquiv_apply]

/-- `g K⁺ g⁻¹` lies in `P`. -/
theorem map_conj_positivePoints_le
    (hP : P = (generalLinearReductionPreimage F N H).map (MulAut.conj g).toMonoidHom) :
    (generalLinearQuotientData F N).positivePoints.map (MulAut.conj g).toMonoidHom ≤ P := by
  rw [hP, ← generalLinearReductionPreimage_bot]
  exact Subgroup.map_mono (generalLinearReductionPreimage_mono bot_le)

end Residue

section Vertex

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}
  (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))

/-- **Reduction at a conjugate of `GL_N(𝒪[F])`.** If `P_x = g K g⁻¹` with
`K = GL_N(𝒪[F])`, the map `p ↦ (g⁻¹ p g mod ϖ)` is a surjection `P_x → GL_N(𝓀[F])` whose
kernel is the radical preimage `P_{x,0+}`. -/
theorem exists_vertexReduction (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric x =
      (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints.map
        (MulAut.conj g).toMonoidHom) :
    ∃ r : D.parahoric x →* GL (Fin N) 𝓀[F], Function.Surjective r ∧
      r.ker = D.parahoricRadical x ∧
      r.ker = ((generalLinearQuotientData F N).positivePoints.map
        (MulAut.conj g).toMonoidHom).subgroupOf (D.parahoric x) ∧
      ∀ (p : D.parahoric x) (u : GL (Fin N) 𝒪[F]),
        GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)
            (g⁻¹ * (p : rationalPoints _) * g) = glIntegralInclusion F N u →
          r p = glResidueMap F N u := by
  let : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    D.base.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPointTopology F (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X
  let : IsTopologicalGroup
      (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPoint_isTopologicalGroup F _
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  obtain ⟨hrad, hquot, hred⟩ := hD.reductiveQuotients.facets.reductive_quotients x
  have hK : D.parahoric x =
      (generalLinearReductionPreimage F N ⊤).map (MulAut.conj g).toMonoidHom := by
    rw [hg, generalLinearReductionPreimage_top]
    rfl
  let r : D.parahoric x →* GL (Fin N) 𝓀[F] :=
    (⊤ : Subgroup (GL (Fin N) 𝓀[F])).subtype.comp (conjResidue hK)
  have hker : r.ker = ((generalLinearQuotientData F N).positivePoints.map
      (MulAut.conj g).toMonoidHom).subgroupOf (D.parahoric x) := by
    rw [← conjResidue_ker hK]
    ext p
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      OneMemClass.coe_eq_one]
  have hrs : Function.Surjective r := fun h =>
    let ⟨a, ha⟩ := conjResidue_surjective hK ⟨h, Subgroup.mem_top h⟩
    ⟨a, congrArg Subtype.val ha⟩
  have hpro₂ : IsProPSubgroup (ringChar 𝓀[F]) r.ker := by
    rw [hker]
    exact (((generalLinearQuotientData F N).localField_isProP_positivePoints
      (generalLinearQuotientData_isReductiveQuotient F N).1).conjugate g).subgroupOf
        (map_conj_positivePoints_le hK)
  have hopen₂ : IsOpen (r.ker : Set (D.parahoric x)) := by
    rw [hker]
    exact continuous_subtype_val.isOpen_preimage _
      (isOpen_map_conj (generalLinearQuotientData F N).localField_isOpen_positivePoints g)
  have hker₁ : (D.parahoricReduction x).ker = D.parahoricRadical x :=
    (D.quotients.quotient x).ker_parahoricReduction hquot
  have hpro₁ : IsProPSubgroup (ringChar 𝓀[F]) (D.parahoricReduction x).ker := by
    rw [hker₁]
    exact ((D.quotients.quotient x).localField_isProP_positivePoints hrad).subgroupOf
      (D.quotients.quotient x).positivePoints_le_integralPoints
  have hopen₁ : IsOpen ((D.parahoricReduction x).ker : Set (D.parahoric x)) := by
    rw [hker₁]
    exact continuous_subtype_val.isOpen_preimage _
      (D.quotients.quotient x).localField_isOpen_positivePoints
  have heq := IsProPSubgroup.ker_eq_ker hpro₁ hpro₂ hopen₁ hopen₂
    ((D.quotients.quotient x).parahoricReduction_surjective hrad hquot) hrs
    (fun H hH hp => @IsConnectedReductive.normal_pGroup_eq_bot _ _ _ _ hred H hH hp)
    (fun H hH hp => generalLinear_normal_pGroup_eq_bot 𝓀[F] N H hH hp)
  exact ⟨r, hrs, heq.symm.trans hker₁, hker, fun p u hu => conjResidue_apply hK p hu⟩

/-- **The radical preimage at a conjugate of `GL_N(𝒪[F])`.** If `P_x = g K g⁻¹`, then
`P_{x,0+} = g K⁺ g⁻¹`, `K⁺` the kernel of reduction on `GL_N(𝒪[F])`. -/
theorem positivePoints_eq_map_conj_of_parahoric_eq (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric x =
      (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints.map
        (MulAut.conj g).toMonoidHom) :
    (D.quotients.quotient x).positivePoints =
      (generalLinearQuotientData F N).positivePoints.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨r, -, hker, hker', -⟩ := exists_vertexReduction D hD x g hg
  have hK : D.parahoric x =
      (generalLinearReductionPreimage F N ⊤).map (MulAut.conj g).toMonoidHom := by
    rw [hg, generalLinearReductionPreimage_top]
    rfl
  have h : (D.quotients.quotient x).positivePoints.subgroupOf (D.parahoric x) =
      ((generalLinearQuotientData F N).positivePoints.map
        (MulAut.conj g).toMonoidHom).subgroupOf (D.parahoric x) := hker.symm.trans hker'
  rw [Subgroup.subgroupOf_inj,
    inf_of_le_left (D.quotients.quotient x).positivePoints_le_integralPoints,
    inf_of_le_left (map_conj_positivePoints_le hK)] at h
  exact h

/-- **Depth-zero quotient at a conjugate of `GL_N(𝒪[F])`.** If `P_x = g K g⁻¹`, the radical
preimage `P_{x,0+}` is normal in `P_x` and `P_x / P_{x,0+} ≃ GL_N(𝓀[F])` by the reduction of
`g⁻¹ p g`. -/
theorem vertex_quotientEquiv (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric x =
      (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints.map
        (MulAut.conj g).toMonoidHom) :
    ∃ hN : (D.parahoricRadical x).Normal,
      letI : (D.parahoricRadical x).Normal := hN
      ∃ e : D.parahoric x ⧸ D.parahoricRadical x ≃* GL (Fin N) 𝓀[F],
        ∀ (p : D.parahoric x) (u : GL (Fin N) 𝒪[F]),
          GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)
              (g⁻¹ * (p : rationalPoints _) * g) = glIntegralInclusion F N u →
            e (p : D.parahoric x ⧸ D.parahoricRadical x) = glResidueMap F N u := by
  obtain ⟨r, hrs, hker, -, hval⟩ := exists_vertexReduction D hD x g hg
  have hN : (D.parahoricRadical x).Normal := hker ▸ r.normal_ker
  let := hN
  exact ⟨hN, (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective r hrs), fun p u hu => hval p u hu⟩

/-- At a vertex facet the finite reductive quotient has `|GL_N(𝓀[F])|` elements. -/
theorem vertex_card_finiteReductiveQuotientGroup (hD : D.SatisfiesGroupAxioms)
    (x : BuildingFacet D.base.toValuationBuildingData)
    (hx : ∃ y, D.base.IsVertex y ∧ x.val = {y}) :
    Nat.card (D.finiteReductiveQuotientGroup x hD) =
      ∏ i : Fin N, (Nat.card 𝓀[F] ^ N - Nat.card 𝓀[F] ^ (i : ℕ)) := by
  obtain ⟨g, hg⟩ := (generalLinearVertexParahoric F N D hD).1 x hx
  obtain ⟨hN, e, -⟩ := vertex_quotientEquiv D hD x g hg
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  rw [card_finiteReductiveQuotientGroup D hD x, Nat.card_congr e.toEquiv, Matrix.card_GL_field,
    Nat.card_eq_fintype_card]

end Vertex

section Diagonal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}
  {g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))}
  {P : Subgroup (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))}

/-- On a conjugate `P = g I g⁻¹` of the standard Iwahori subgroup, the residues of the diagonal
entries of `g⁻¹ p g`, computed as the depth-zero reduction of the Iwahori model onto the
diagonal torus. -/
def conjDiagonal (hP : P = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    P →* (Fin N → 𝓀[F]ˣ) :=
  (diagTorusPointsEquiv F N).toMonoidHom.comp
    ((iwahoriQuotientData F N).parahoricReduction.comp
      ((MulEquiv.subgroupCongr (iwahoriModelData_integralPoints F N).symm).toMonoidHom.comp
        (conjEquiv hP).toMonoidHom))

theorem conjDiagonal_apply
    (hP : P = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom)
    (p : P) {u : GL (Fin N) 𝒪[F]}
    (hu : GeneralLinear.rationalPointsEquiv N (CommRingCat.of F) (g⁻¹ * (p : rationalPoints _) * g) =
      glIntegralInclusion F N u) (i : Fin N) :
    ((conjDiagonal hP p i : 𝓀[F]ˣ) : 𝓀[F]) =
      IsLocalRing.residue 𝒪[F] ((u : Matrix (Fin N) (Fin N) 𝒪[F]) i i) :=
  diagTorusPointsEquiv_parahoricReduction F N _ (by
    change GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)
      ((conjEquiv hP p : rationalPoints _)) = _
    rw [conjEquiv_apply]
    exact hu) i

theorem conjDiagonal_surjective
    (hP : P = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    Function.Surjective (conjDiagonal hP) := by
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  exact (diagTorusPointsEquiv F N).surjective.comp
    (((iwahoriQuotientData F N).parahoricReduction_surjective
      (iwahoriQuotientData_isReductiveQuotient F N).1
      (iwahoriQuotientData_isReductiveQuotient F N).2.1).comp
      ((MulEquiv.subgroupCongr (iwahoriModelData_integralPoints F N).symm).surjective.comp
        (conjEquiv hP).surjective))

/-- The kernel of `conjDiagonal` is `g I⁺ g⁻¹ ∩ P`. -/
theorem conjDiagonal_ker
    (hP : P = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    (conjDiagonal hP).ker =
      ((generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom).subgroupOf P := by
  ext p
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_map_conj_iff, ← conjEquiv_apply hP p]
  have h : conjDiagonal hP p = 1 ↔ (iwahoriQuotientData F N).parahoricReduction
      (MulEquiv.subgroupCongr (iwahoriModelData_integralPoints F N).symm (conjEquiv hP p)) = 1 :=
    (diagTorusPointsEquiv F N).map_eq_one_iff
  rw [h, ← MonoidHom.mem_ker, iwahoriQuotientData_ker_parahoricReduction,
    Subgroup.mem_subgroupOf]
  rfl

end Diagonal

section Chamber

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}
  (D : KPBuildingDatum (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))

/-- `g I⁺ g⁻¹` is an open pro-`p` subgroup of `GL_N(F)`, `p` the residue characteristic. -/
theorem isOpen_isProP_map_conj_iwahoriPositive
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :
    letI : TopologicalSpace
        (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
      rationalPointTopology F (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X
    IsOpen (((generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom :
        Subgroup (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))) :
        Set (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))) ∧
      IsProPSubgroup (ringChar 𝓀[F])
        ((generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom) := by
  let : TopologicalSpace (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPointTopology F (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X
  let : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    (isConnectedReductive_generalLinear F (Fin N)).smooth
  let : IsTopologicalGroup
      (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPoint_isTopologicalGroup F _
  refine ⟨isOpen_map_conj (isOpen_generalLinearIwahoriPositivePoints F N) g, ?_⟩
  have h := (iwahoriQuotientData F N).localField_isProP_positivePoints
    (iwahoriQuotientData_isReductiveQuotient F N).1
  rw [iwahoriQuotientData_positivePoints] at h
  exact h.conjugate g

/-- **The radical preimage at a conjugate of the Iwahori subgroup.** If `P_C = g I g⁻¹` for a
chamber `C`, then `P_{C,0+} = g I⁺ g⁻¹`. The image of `P_{C,0+}` under the diagonal residue map
`P_C → (𝓀[F]ˣ)^N` is a normal `p`-subgroup, hence trivial, so `P_{C,0+} ⊆ g I⁺ g⁻¹`; equality
holds since `P_{C,0+}` is a maximal open pro-`p` subgroup of `G(F)^0`. -/
theorem positivePoints_eq_map_conj_of_parahoric_eq_iwahori (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric C = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    (D.quotients.quotient C).positivePoints =
      (generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom := by
  let : Smooth (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom :=
    D.base.isConnectedReductive.smooth
  let : TopologicalSpace (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPointTopology F (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X
  let : IsTopologicalGroup
      (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPoint_isTopologicalGroup F _
  let : HenselianLocalRing 𝒪[F] := henselianLocalRing_integer
  let : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  obtain ⟨hrad, hquot, -⟩ := hD.reductiveQuotients.facets.reductive_quotients C
  have hH'P : (generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom ≤
      D.parahoric C := by
    rw [hg]
    exact Subgroup.map_mono (generalLinearIwahoriPositivePoints_le F N)
  obtain ⟨hopen₂, hpro₂⟩ := isOpen_isProP_map_conj_iwahoriPositive (F := F) (N := N) g
  have hker₁ : (D.parahoricReduction C).ker = D.parahoricRadical C :=
    (D.quotients.quotient C).ker_parahoricReduction hquot
  have hpro₁ : IsProPSubgroup (ringChar 𝓀[F]) (D.parahoricReduction C).ker := by
    rw [hker₁]
    exact ((D.quotients.quotient C).localField_isProP_positivePoints hrad).subgroupOf
      (D.quotients.quotient C).positivePoints_le_integralPoints
  have hle : (D.parahoricReduction C).ker ≤ (conjDiagonal hg).ker :=
    hpro₁.le_ker_of_normal (conjDiagonal hg) (by
      rw [conjDiagonal_ker hg]
      exact continuous_subtype_val.isOpen_preimage _ hopen₂)
      (conjDiagonal_surjective hg) (fun K _ hK => eq_bot_of_isPGroup_units_pi _ K hK)
  have hle' : (D.quotients.quotient C).positivePoints ≤
      (generalLinearIwahoriPositivePoints F N).map (MulAut.conj g).toMonoidHom := by
    intro y hy
    have hyP : y ∈ D.parahoric C := (D.quotients.quotient C).positivePoints_le_integralPoints hy
    have h₁ : (⟨y, hyP⟩ : D.parahoric C) ∈ (D.parahoricReduction C).ker := by
      rw [hker₁]
      exact hy
    have h₂ := hle h₁
    rw [conjDiagonal_ker hg] at h₂
    exact h₂
  have hmax := (BruhatTits.MaximalProP.facetPositive_maximal_iff_isChamber hD C).2 hC
  exact (hmax.2.2.2 _ hle' (hH'P.trans
      ((D.parahoric_eq_pointwiseFixer_inf hD C).le.trans inf_le_right))
      hopen₂ hpro₂).symm

/-- **Reduction at a conjugate of the Iwahori subgroup.** If `P_C = g I g⁻¹` for a chamber `C`,
the map `p ↦ (residues of the diagonal entries of g⁻¹ p g)` is a surjection
`P_C → (𝓀[F]ˣ)^N` whose kernel is the radical preimage `P_{C,0+}`. -/
theorem exists_chamberReduction (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric C = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    ∃ r : D.parahoric C →* (Fin N → 𝓀[F]ˣ), Function.Surjective r ∧
      r.ker = D.parahoricRadical C ∧
      ∀ (p : D.parahoric C) (u : GL (Fin N) 𝒪[F]),
        GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)
            (g⁻¹ * (p : rationalPoints _) * g) = glIntegralInclusion F N u →
          ∀ i : Fin N, ((r p i : 𝓀[F]ˣ) : 𝓀[F]) =
            IsLocalRing.residue 𝒪[F] ((u : Matrix (Fin N) (Fin N) 𝒪[F]) i i) := by
  refine ⟨conjDiagonal hg, conjDiagonal_surjective hg, ?_,
    fun p u hu i => conjDiagonal_apply hg p hu i⟩
  rw [conjDiagonal_ker hg, ← positivePoints_eq_map_conj_of_parahoric_eq_iwahori D hD C hC g hg]

/-- **Depth-zero quotient at a conjugate of the Iwahori subgroup.** If `P_C = g I g⁻¹` for a
chamber `C`, the radical preimage `P_{C,0+}` is normal in `P_C` and
`P_C / P_{C,0+} ≃ (𝓀[F]ˣ)^N` by the residues of the diagonal entries of `g⁻¹ p g`. -/
theorem chamber_quotientEquiv (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val)
    (g : rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hg : D.parahoric C = (generalLinearIwahoriPoints F N).map (MulAut.conj g).toMonoidHom) :
    ∃ hN : (D.parahoricRadical C).Normal,
      letI : (D.parahoricRadical C).Normal := hN
      ∃ e : D.parahoric C ⧸ D.parahoricRadical C ≃* (Fin N → 𝓀[F]ˣ),
        ∀ (p : D.parahoric C) (u : GL (Fin N) 𝒪[F]),
          GeneralLinear.rationalPointsEquiv N (CommRingCat.of F)
              (g⁻¹ * (p : rationalPoints _) * g) = glIntegralInclusion F N u →
            ∀ i : Fin N,
              ((e (p : D.parahoric C ⧸ D.parahoricRadical C) i : 𝓀[F]ˣ) : 𝓀[F]) =
                IsLocalRing.residue 𝒪[F] ((u : Matrix (Fin N) (Fin N) 𝒪[F]) i i) := by
  obtain ⟨r, hrs, hker, hval⟩ := exists_chamberReduction D hD C hC g hg
  have hN : (D.parahoricRadical C).Normal := hker ▸ r.normal_ker
  let := hN
  exact ⟨hN, (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective r hrs), fun p u hu i => hval p u hu i⟩

/-- At a chamber the finite reductive quotient has `(q - 1)^N` elements. -/
theorem chamber_card_finiteReductiveQuotientGroup (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val) :
    Nat.card (D.finiteReductiveQuotientGroup C hD) = (Nat.card 𝓀[F] - 1) ^ N := by
  obtain ⟨g, hg⟩ := (generalLinearChamberParahoric F N D hD).1 C hC
  obtain ⟨hN, e, -⟩ := chamber_quotientEquiv D hD C hC g hg
  rw [card_finiteReductiveQuotientGroup D hD C, Nat.card_congr e.toEquiv,
    ← card_diagTorus_rationalPoints F N, Nat.card_congr (diagTorusPointsEquiv F N).toEquiv]

/-- If the special fibre of the neutral model at a facet `C` is connected reductive, every
positive point of `C` is a positive point of each face `Fa ≼ C`: its integral section reduces to
`1` in the special fibre at `C`, and the model morphism from `C` to `Fa` carries it to a section
reducing to `1` at `Fa`. -/
theorem positivePoints_le_of_isConnectedReductive
    (C Fa : BuildingFacet D.base.toValuationBuildingData)
    (h : FacetPrecedes D.base.toValuationBuildingData Fa C)
    (hrad : IsUnipotentRadical (D.quotients.quotient C).radicalInclusion)
    (hred : IsConnectedReductive (D.models.facetModels.model C).neutral.specialFibre) :
    (D.quotients.quotient C).positivePoints ≤ (D.quotients.quotient Fa).positivePoints := by
  have hrange := hrad.range_eq_bot hred.hasTrivialUnipotentRadical
  have hradpts : (D.quotients.quotient C).radicalPoints = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ≫ (D.quotients.quotient C).radicalInclusion.hom.hom ∈
        (SubgroupFunctor.range (D.quotients.quotient C).radicalInclusion).carrier
          (Over.mk (𝟙 _)) := ⟨y, rfl⟩
    rw [hrange] at hy
    exact hy
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨rationalPoints.map (D.models.facetModels.morphism Fa C h).neutral.hom s, ?_,
    (D.models.facetModels.morphism Fa C h).neutral_integralPointMap s⟩
  change (D.models.facetModels.model Fa).neutral.reduction
      (rationalPoints.map (D.models.facetModels.morphism Fa C h).neutral.hom s) ∈
    (D.quotients.quotient Fa).radicalPoints
  have hs' : (D.models.facetModels.model C).neutral.reduction s = 1 := by
    have hs₁ : (D.models.facetModels.model C).neutral.reduction s ∈
        (D.quotients.quotient C).radicalPoints := hs
    rw [hradpts] at hs₁
    exact hs₁
  rw [(D.models.facetModels.morphism Fa C h).neutral_reduction_naturality s, hs', map_one]
  exact one_mem _

/-- **The special fibre at a chamber is not reductive for `N ≥ 2`.** Write `P_C = g I g⁻¹`.
The parahoric `g K g⁻¹` of a vertex is a compact subgroup of `G(F)^0` containing `P_C`, so it is
the parahoric of a face `Fa ≼ C`, and `P_{Fa,0+} = g K⁺ g⁻¹`. If the special fibre at `C` were
connected reductive, then `g I⁺ g⁻¹ = P_{C,0+} ⊆ P_{Fa,0+} = g K⁺ g⁻¹`, so `I⁺ ⊆ K⁺`; but
`[I⁺ : K⁺] = q ^ (N choose 2) > 1`. -/
theorem chamber_not_isConnectedReductive (hD : D.SatisfiesGroupAxioms)
    (C : BuildingFacet D.base.toValuationBuildingData) (hC : D.base.IsChamber C.val)
    (hN : 2 ≤ N) :
    ¬ IsConnectedReductive (D.models.facetModels.model C).neutral.specialFibre := by
  intro hred
  let : TopologicalSpace (rationalPoints (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F))) :=
    rationalPointTopology F (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X
  let : IsAffine (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.left :=
    isAffine_of_isAffineHom (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom
  obtain ⟨g, hg⟩ := (generalLinearChamberParahoric F N D hD).1 C hC
  obtain ⟨x', -, hx'⟩ := (generalLinearVertexParahoric F N D hD).2 g
  have hH0 : D.parahoric x' ≤ D.base.zeroSubgroup :=
    (D.parahoric_eq_pointwiseFixer_inf hD x').le.trans inf_le_right
  have hHc : IsCompact (D.parahoric x' : Set (rationalPoints
      (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))) :=
    IntegralModel.isCompact_integralPoints_localField _
  have hPC : D.parahoric C = BruhatTits.MaximalProP.facetZeroFixer D C :=
    hD.bruhatTitsGroupSchemes.neutral_points (BuildingModelIndex.ofFacet C)
  have hCH : BruhatTits.MaximalProP.facetZeroFixer D C ≤ D.parahoric x' := by
    rw [← hPC, hg, hx']
    exact Subgroup.map_mono (generalLinearIwahoriPoints_le_integralPoints F N)
  obtain ⟨Fa, hFa, hprec⟩ :=
    BruhatTits.MaximalProP.exists_facetZeroFixer_eq_of_isCompact hD C _ hH0 hHc hCH
  have hPFa : D.parahoric Fa = BruhatTits.MaximalProP.facetZeroFixer D Fa :=
    hD.bruhatTitsGroupSchemes.neutral_points (BuildingModelIndex.ofFacet Fa)
  have hgFa : D.parahoric Fa =
      (GeneralLinear.standardIntegralModel 𝒪[F] F (Fin N)).integralPoints.map
        (MulAut.conj g).toMonoidHom := by
    rw [hPFa, ← hFa, hx']
  obtain ⟨hrad, -, -⟩ := hD.reductiveQuotients.facets.reductive_quotients C
  have hle := positivePoints_le_of_isConnectedReductive D C Fa hprec hrad hred
  rw [positivePoints_eq_map_conj_of_parahoric_eq D hD Fa g hgFa,
    positivePoints_eq_map_conj_of_parahoric_eq_iwahori D hD C hC g hg,
    Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective] at hle
  have h1 := Subgroup.relIndex_eq_one.mpr hle
  rw [positivePoints_relIndex_generalLinearIwahoriPositivePoints] at h1
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hc : N.choose 2 ≠ 0 := (Nat.choose_pos hN).ne'
  exact (Nat.one_lt_pow hc hq).ne' h1

end Chamber

end Langlands.Geometry.Building.GeneralLinearDepthZero
