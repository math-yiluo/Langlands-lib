import Langlands.Ngo.Hitchin.RegularFramingRank
import Langlands.Ngo.Hitchin.RegularTorusGeometry
import Langlands.Ngo.Hitchin.PicardReductionGeometry
import Langlands.Ngo.Hitchin.PicardAffineRankIffProof
import Langlands.GroupScheme.Torus.RelativeDiagonalizableSplit
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.HomogeneousQuotientDimension
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Computing the dimensional contribution of a regular marking -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)
open Langlands.GroupScheme Langlands.AbelianScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

private theorem dimension_of_chart {Ω : Type u} [Field Ω]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (T : CommGroupScheme (Spec (.of Ω))) [IsAffineHom T.X.hom]
    (e : T.toGrp ≅ RelativeMultiplicativeType.diagonalizable (Spec (.of Ω)) M) :
    Lie.dimension T.toGrp = Module.finrank ℤ M := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ M
  let b : M ≃+ (I → ℤ) := (Module.Free.chooseBasis ℤ M).equivFun.toAddEquiv
  let f : T.toGrp ≅ splitTorus (Spec (.of Ω)) I :=
    e ≪≫ RelativeMultiplicativeType.diagonalizableSplitIso _ b
  have ht : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨f⟩⟩
  let g : T ≅ splitTorus.commGroupScheme (Spec (.of Ω)) I := CommGroupScheme.isoOfGroupIso f
  let l : characterLattice T ≃+ M :=
    ((characterLattice.congr g).trans (splitTorus.characterLatticeEquiv Ω I)).trans b.symm
  exact ht.finrank_characterLattice_eq_lieDimension.symm.trans l.toIntLinearEquiv.finrank_eq

theorem regularFramingRank : RegularFramingRankStatement.{u} := by
  intro k Ω _ _ _ X T C rs π _ _ P _ _ M _ _ _ J₀ _ _ H t p x hx
  let v := mark X x ≫ p.left
  obtain ⟨b,hb⟩ := LangWeil.SpaceFamily.exists_lift_of_surjective π.left v
  obtain ⟨w,hw⟩ := LangWeil.SpaceFamily.exists_lift_of_surjective P.hom (v ≫ C.hom)
  have hreg : Set.range v ⊆ rs := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum Ω) y (IsLocalRing.closedPoint Ω)]
    exact hx
  let F : RegularTorusFrame rs π P (Over.mk v) := ⟨b,w,hb,hreg,hw⟩
  let G := markedGroup X J₀ p x
  let e : G.toGrp ≅ RelativeMultiplicativeType.diagonalizable (Spec (.of Ω)) M :=
    (baseChangeCompIso p.left (mark X x) J₀.toGrp).symm ≪≫ H.splitIso F
  have : IsAffineHom (centralizer X J₀ p).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J₀.X.hom p.left inferInstance
  have : IsAffineHom G.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) (centralizer X J₀ p).X.hom
      (mark X x) inferInstance
  have : Smooth (centralizer X J₀ p).X.hom :=
    inferInstanceAs (Smooth (pullback.snd J₀.X.hom p.left))
  have : Smooth G.X.hom :=
    inferInstanceAs (Smooth (pullback.snd (centralizer X J₀ p).X.hom (mark X x)))
  have hdim := dimension_of_chart G e
  have eq {n : ℕ} (h : SmoothOfRelativeDimension n G.X.hom) : n = Module.finrank ℤ M :=
    (Lie.dimension_eq_of_smoothOfRelativeDimension G.toGrp h).symm.trans hdim
  obtain ⟨r,hr⟩ := PicardKernelComparison.uniform_dimension G.toGrp ‹Smooth G.X.hom›
  refine ⟨eq hr ▸ hr, ?_⟩
  intro L E proj
  have ranks (a d : ℕ) : HasChevalleyRanks L.group a d ↔
      HasChevalleyRanks E.group a (Module.finrank ℤ M + d) := by
    constructor
    · intro h
      obtain ⟨n,hn,he⟩ := proj.ranks h
      rwa [eq hn] at he
    · intro he
      obtain ⟨b',s,hl⟩ := exists_chevalleyRanks L.group L.smooth
      obtain ⟨f,_,hf,⟨n,hn⟩,q,hq⟩ := proj
      have hk : SmoothOfRelativeDimension n (kernel f).X.hom :=
        MorphismProperty.of_isPullback (kernel_isPullback_scheme f) hn
      have hm : SmoothOfRelativeDimension n G.X.hom := by
        rw [← Over.w q.hom.hom]
        simpa only [zero_add] using (inferInstance :
          SmoothOfRelativeDimension (0 + n) (q.hom.hom.left ≫ (kernel f).X.hom))
      obtain ⟨ha,hd⟩ := framingRank Ω E.group L.group E.smooth L.smooth f n hf hn
        a _ b' s he hl
      rw [eq hm] at hd
      rwa [ha, Nat.add_left_cancel hd]
  refine ⟨ranks, fun d => ⟨?_, ?_⟩⟩
  · rintro ⟨L',a,h⟩
    exact ⟨a, (ranks a d).mp (UnframedPicardRepresentation.transfer_ranks (P := L') (Q := L) h)⟩
  · rintro ⟨a,h⟩
    exact ⟨L,a,(ranks a d).mpr h⟩

end Langlands.Ngo.Hitchin
