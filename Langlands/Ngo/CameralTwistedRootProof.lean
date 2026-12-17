import Langlands.Ngo.CameralRootSubgroup
import Langlands.Ngo.CameralRootSplitRange
import Langlands.Ngo.CameralRootChart
import Langlands.Ngo.CameralRootOpenProof

/-! # The geometric root subgroup over a twisted quotient -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u v w z

namespace Langlands.Ngo
namespace Cameral.RootDescent
open FixedChart

local instance {B C : Scheme.{u}} (b : B ⟶ C) [IsAffine B] : IsAffine (Over.mk b).left :=
  inferInstanceAs (IsAffine B)

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T U : Over S} {c : T ⟶ A.base.bundle} (F : TwistedFixed A)

private lemma eval_relabel {b : T ⟶ A.base.bundle} (p : Frame A (.id ρ) c) (e : c = b)
    (x : Over.mk c.left ⟶ F.group.X) (y : Over.mk b.left ⟶ F.group.X) (h : y.left = x.left) :
    F.evaluation.eval (p.relabel e) y = F.evaluation.eval p x := by
  subst b
  obtain rfl : y = x := by ext1; exact h
  rfl

private lemma eval_res (x : Over.mk c.left ⟶ F.group.X) (g : U ⟶ T) :
    familyRes g rfl (F.evaluation.inFrames (.id ρ) c x) =
      F.evaluation.inFrames (.id ρ) (g ≫ c) (overParameter g rfl ≫ x) := by
  apply Subtype.ext
  funext V l p
  exact eval_relabel F p (Category.assoc l g c).symm
    (overParameter l rfl ≫ overParameter g rfl ≫ x) (overParameter (l ≫ g) rfl ≫ x)
    (Category.assoc l.left g.left x.left)

variable {M : FixedModel k P} (N : RootModel M)

private theorem criterion [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) (L : Type u) [Field L] [IsAlgClosed L]
    (p : Spec (.of L) ⟶ T.left) :
    Good F L (p ≫ x.left) ↔
      RootModel.chartMap M (Over.mk (param s c))
        (equiv (.id ρ) s c (F.evaluation.inFrames (.id ρ) c x)) (p (IsLocalRing.closedPoint L)) ∈
          Set.range N.incl.hom.hom.left := by
  let g : Over.mk (p ≫ T.hom) ⟶ T := Over.homMk p
  let t := ρ.F.map g.op s
  let d := g ≫ c
  let y : Over.mk d.left ⟶ F.group.X := overParameter g rfl ≫ x
  let m : Over.mk (param t d) ⟶ Over.mk (param s c) := Over.homMk p (param_pre s c g).symm
  have : Subsingleton (Over.mk (param t d)).left := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  have hm := N.mem_map_iff m (IsLocalRing.closedPoint L)
    (equiv (.id ρ) s c (F.evaluation.inFrames (.id ρ) c x))
  refine Iff.trans (mem_iff_at F (.id ρ) d y).symm ?_
  refine (mem_rootFamilies_iff_rootPoints (.id ρ) t d _).trans (Iff.trans ?_ hm)
  have he := equiv_naturality (s := s) g rfl rfl (F.evaluation.inFrames (.id ρ) c x)
  rw [eval_res] at he
  exact iff_of_eq (congrArg (fun z => z ∈ rootPoints k P (test t d)) he)

include N in
private theorem local_open [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (x : Over.mk c.left ⟶ F.group.X) :
    ∃ (V : Scheme.{u}) (j : V ⟶ T.left), IsOpenImmersion j ∧ IsAffineHom j ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ T.left),
        Good F L (p ≫ x.left) ↔ p (IsLocalRing.closedPoint L) ∈ Set.range j := by
  let z := RootModel.chartMap M (Over.mk (param s c))
    (equiv (.id ρ) s c (F.evaluation.inFrames (.id ρ) c x))
  have := N.immersion
  have := N.affine
  have := M.affine
  have : IsAffineHom N.incl.hom.hom.left := inferInstance
  refine ⟨_, pullback.snd N.incl.hom.hom.left z, inferInstance, inferInstance, ?_⟩
  intro L _ _ p
  rw [Scheme.Pullback.range_snd]
  exact criterion F N s c x L p

include N in
theorem of_split : Nonempty (TwistedRoot F) := by
  obtain ⟨𝒰, h𝒰⟩ := framed_cover ρ (F.group.X.hom ≫ A.base.bundle.hom)
  suffices h : ∀ i, ∃ (V : Scheme.{u}) (j : V ⟶ 𝒰.X i), IsOpenImmersion j ∧ IsAffineHom j ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ 𝒰.X i),
        Good F L (p ≫ 𝒰.f i) ↔ p (IsLocalRing.closedPoint L) ∈ Set.range j by
    obtain ⟨U, ha, hu⟩ := descend (fun L _ _ => Good F L) 𝒰 h
    exact subgroup F U hu ha
  intro i
  obtain ⟨hi, ⟨s⟩⟩ := h𝒰 i
  let c : Over.mk (𝒰.f i ≫ F.group.X.hom ≫ A.base.bundle.hom) ⟶ A.base.bundle :=
    Over.homMk (𝒰.f i ≫ F.group.X.hom) (Category.assoc _ _ _)
  let x : Over.mk c.left ⟶ F.group.X := Over.homMk (𝒰.f i)
  exact local_open F N s c x

end Cameral.RootDescent

/-- Ngô, Lemma 2.4.6 over a twisted quotient. The open affine subgroup
represents the geometric root condition in every system of frames. -/
theorem cameralTwistedRoot : CameralTwistedRootStatement.{u,v,w,z} := by
  intro k _ X _ _ _ I _ Y _ _ _ P _ b hg S f D _ ρ a A F
  obtain ⟨N⟩ := cameralRootOpen k I X Y P b hg (Cameral.fixedModel hg)
  exact Cameral.RootDescent.of_split F N

end Langlands.Ngo
