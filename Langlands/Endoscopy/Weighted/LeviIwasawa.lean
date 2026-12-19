import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic

/-! # The quotient Iwasawa formula along the parabolic of an integral cocharacter -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj ENNReal

universe u

local instance leviPointTop {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

local instance leviPointGroup {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] :
    IsTopologicalGroup (GroupScheme.rationalPoints H) :=
  rationalPoint_isTopologicalGroup F H

local instance leviPointMeasurable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : MeasurableSpace (GroupScheme.rationalPoints H) := borel _

local instance leviPointBorel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : BorelSpace (GroupScheme.rationalPoints H) := ⟨rfl⟩

/-- The quotient Iwasawa formula `dg = dl du dk` on the rational points of a connected
reductive group `G` with a hyperspecial integral model `M` (Waldspurger 2009, §4.4, p. 146).

The cocharacter `χ` of the model gives the parabolic `P_G(λ) = L U` of its generic
cocharacter `λ`, with Levi `L = Z_G(λ)` and unipotent radical `U = U_G(λ)`; `K` is the
group of integral points. The Haar measures `dg`, `dl`, `du` give mass one to `K`,
`L(F) ∩ K` and `U(F) ∩ K`, and `dk` is the restriction of `dg` to `K`. For a closed
subgroup `H` of `G(F)` equal to the image of a subgroup `H_L` of `L(F)`, with Haar
measures on `H` and `H_L` that correspond, and quotient measures compatible with them,
integration over `H \ G(F)` is integration of `H l u k` over `H_L \ L(F)`, `U(F)`, `K`. -/
def LeviIwasawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
    GroupScheme.IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffine (M.cellLevi χ).X.left] [LocallyOfFiniteType (M.cellLevi χ).X.hom]
      (dg : Measure (GroupScheme.rationalPoints G)) [dg.IsHaarMeasure]
      (dl : Measure (GroupScheme.rationalPoints (M.cellLevi χ))) [dl.IsHaarMeasure]
      (du : Measure (GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))) [du.IsHaarMeasure],
    dg (M.integralPoints : Set (GroupScheme.rationalPoints G)) = 1 →
    dl (GroupScheme.rationalPoints.map (M.cellLeviHom χ) ⁻¹' M.integralPoints) = 1 →
    du {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} = 1 →
    ∀ (H : Subgroup (GroupScheme.rationalPoints G))
      (HL : Subgroup (GroupScheme.rationalPoints (M.cellLevi χ)))
      (hf : HL.map (GroupScheme.rationalPoints.map (M.cellLeviHom χ)) ≤ H),
      IsClosed (H : Set (GroupScheme.rationalPoints G)) →
      H ≤ HL.map (GroupScheme.rationalPoints.map (M.cellLeviHom χ)) →
    ∀ (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (dhL : Measure HL) [dhL.IsHaarMeasure] [dhL.IsMulRightInvariant],
      dh = dhL.map (fun h : HL =>
        (⟨GroupScheme.rationalPoints.map (M.cellLeviHom χ) h, hf ⟨h, h.2, rfl⟩⟩ : H)) →
    ∀ [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      [MeasurableSpace (LeftQuotient HL)] [BorelSpace (LeftQuotient HL)]
      (ν : Measure (LeftQuotient H)) (νL : Measure (LeftQuotient HL)),
      IsCompatible H dg dh ν → IsCompatible HL dl dhL νL →
      ∀ Φ : LeftQuotient H → ℝ≥0∞, Measurable Φ →
        ∫⁻ q, Φ q ∂ν = ∫⁻ p, ∫⁻ t, ∫⁻ c : M.integralPoints,
          Φ (Quotient.mk _ (GroupScheme.rationalPoints.map (M.cellLeviHom χ) p.out *
            ((t : GroupScheme.rationalPoints G) * c))) ∂(dg.comap Subtype.val) ∂du ∂νL

end Langlands.Endoscopy.Weighted
