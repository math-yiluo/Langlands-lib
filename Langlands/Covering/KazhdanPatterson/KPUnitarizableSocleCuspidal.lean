import Langlands.Covering.KazhdanPatterson.KPUnitarizableSocle
import Langlands.Covering.KazhdanPatterson.KPLeviQuasicuspidalOfStandard

/-! # Strict spectra and unitarizable socles from standard cuspidality of the transport -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Cuspidal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

/-- The strict maximal Jacquet spectral test from the norms of Jacquet profile scalars, with
standard cuspidality of the transport `A` of `τ` to the covered standard Levi in place of
quasicuspidality of `τ`. Let `τ` be irreducible with `A` standard cuspidal, let the `n`-th power
of the lifted uniformizer in block `i` act on `τ` by `zf i`, and let `A` have the regular central
character `χ`. Let `π` be a genuine subquotient of the normalized induction of `τ` whose pullback
to the covered Levi of the full root set embeds in the induction of `A`. If for every `0 < j < m`
and every Jacquet profile `e` of `π` the product of the norms `‖zf (e p)‖` over the first `j`
blocks `p` is below one, then `π` passes the strict maximal Jacquet spectral test. -/
theorem hasStrictKPMaximalJacquetSpectra_of_profileNorms_of_standardCuspidal
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; IsKPStandardCuspidal σ D hn I
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj))
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin m → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology
      SmoothRep.IsSubquotient π.obj ((kpNormalizedInduction σ D hn ε B).obj τ).obj)
    (ι : letI := D.topology
      SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ⟶
        (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
            τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hnorm : letI := D.topology; ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
          τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1) :
    HasStrictKPMaximalJacquetSpectra σ D hn ε π :=
  hasStrictKPMaximalJacquetSpectra_of_profileNorms hd σ κ H c mB D hn ε τ
    (isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn I
      (kpRootShape_leviRootSubsetEquiv _ B) τ.obj hA)
    hτirr zf hzτ χ hχ hreg π hπ ι hι hnorm

local notation "Ind" => Functor.obj (kpLeviInduction σ D hn (Finset.subset_univ I))

/-- **Unitarizable genuine representations from strict profile norms**, with standard
cuspidality of the transport `A` of `τ` to the covered standard Levi in place of
quasicuspidality of `τ`. Let `τ` be an irreducible genuine representation of the uniform covered
Levi with `m > 0` blocks of size `d` whose transport `A` is standard cuspidal. Suppose the `n`-th
power of the lifted uniformizer in block `i` acts on `τ` by the scalar `zf i`, `A` has the
regular central character `χ`, and the centre of the cover acts on `τ` through a unitary
character `ω`. Let `V` be an irreducible smooth representation of the whole covered standard
Levi with an injective intertwiner into the induction of `A`. Suppose that for every `0 < j < m`
and every Jacquet profile `e` of `V`, the product of the norms `‖zf (e p)‖` over the first `j`
blocks `p` is below one. Then `V` is the pullback of an irreducible, admissible and unitarizable
genuine representation `π` of the cover. -/
theorem exists_isUnitarizable_of_profileNorms_of_standardCuspidal (hm : 0 < m)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hA : letI := D.topology; IsKPStandardCuspidal σ D hn I
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ.obj))
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin m → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (hωnorm : ∀ z, ‖(ω z : ℂ)‖ = 1)
    (hω : letI := D.topology; ∀ (z : Subgroup.center σ.Extension) (v : τ.obj),
      τ.obj.representation
        (⟨(z : σ.Extension), center_le_leviPreimage B σ z.property⟩ : leviPreimage B σ) v =
          (ω z : ℂ) • v)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; V.IsIrreducible)
    (ι : letI := D.topology;
      V ⟶ Ind (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hnorm : letI := D.topology; ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
          τ.obj) V e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1) :
    ∃ π : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      (letI := D.topology; π.obj.IsIrreducible) ∧ (letI := D.topology; π.obj.IsAdmissible) ∧
        (letI := D.topology; IsUnitarizable π.obj.representation) ∧
        Nonempty (letI := D.topology; SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ≅ V) :=
  exists_isUnitarizable_of_profileNorms hd σ κ H c mB D hn ε hm τ
    (isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape σ D hn I
      (kpRootShape_leviRootSubsetEquiv _ B) τ.obj hA)
    hτirr zf hzτ χ hχ hreg ω hωnorm hω V hV ι hι hnorm

end Cuspidal

end Langlands.KazhdanPatterson
