import Langlands.GroupScheme.TorsorExcisionFamily
import Langlands.GroupScheme.TorsorOpenModel

/-! # A representing scheme for the sheaf of compatible families -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace (fppfTopology)
open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {G H : GroupScheme S} {U K D : Over S} {i : K ⟶ U} {j : K ⟶ D}
    (s : Square i j) (B : Patch G i j)
include s

lemma emptyTest (T : Over S) [IsEmpty T.left] : Subsingleton ((families B).obj (op T)) := by
  have h : (⊥ : Sieve T) ∈ fppfTopology S T := coverOfPoints _ fun x => isEmptyElim x
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp (families_sheaf s B)
  exact ⟨fun x y => (hF _ h).isSeparatedFor.ext (t₁ := x) (t₂ := y) (fun {_ _} h => h.elim)⟩

lemma sigma_section {I : Type u} (V : I → Over S) (z : ∀ i, (families B).obj (op (V i))) :
    Nonempty ((families B).obj (op (sigmaOver V))) := by
  have hc : Presieve.Arrows.Compatible (families B) (sigmaOverι V) z := by
    intro a b T f g hfg
    by_cases h : a = b
    · subst b
      have : Mono (sigmaOverι V a) := Over.mono_of_mono_left _
      obtain rfl := (cancel_mono (sigmaOverι V a)).mp hfg
      rfl
    · have : IsEmpty T.left := isEmpty_of_commSq_sigmaι_of_ne (g := fun i => (V i).left)
        (show CommSq f.left g.left (Sigma.ι (fun i => (V i).left) a)
          (Sigma.ι (fun i => (V i).left) b) from ⟨congrArg (fun k => k.left) hfg⟩) h
      exact (emptyTest s B T).elim _ _
  have hm : Sieve.ofArrows V (sigmaOverι V) ∈ fppfTopology S (sigmaOver V) := by
    apply coverOfPoints
    intro x
    obtain ⟨a,y,hy⟩ := (sigmaOpenCover (fun i => (V i).left)).exists_eq x
    exact ⟨V a, sigmaOverι V a, Sieve.ofArrows_mk _ _ a, inferInstance, inferInstance, y, hy⟩
  have hs : Presieve.IsSheafFor (families B) (Presieve.ofArrows V (sigmaOverι V)) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type _ _).mp (families_sheaf s B) _ hm
  exact ⟨((Presieve.isSheafFor_arrows_iff _ _).mp hs z hc).exists.choose⟩

variable (emb : G ⟶ H) [IsOpenImmersion emb.hom.hom.left] [IsAffineHom H.X.hom]

include emb in
lemma represent : ∃ X, Nonempty ((families B).RepresentableBy X) := by
  have := s.opn
  have := s.et
  let V : ULift.{u} Bool → Over S := fun l => if l.down then total B.P else total B.Q
  have h (l : ULift.{u} Bool) : Flat (V l).hom ∧ LocallyOfFinitePresentation (V l).hom ∧
      Nonempty ((families B).obj (op (V l))) := by
    rcases l with ⟨_ | _⟩
    · change Flat (B.Q.X.hom ≫ D.hom) ∧ LocallyOfFinitePresentation (B.Q.X.hom ≫ D.hom) ∧ _
      exact ⟨inferInstance, inferInstance, ⟨fromQ (B := B) s (𝟙 (total B.Q))⟩⟩
    · change Flat (B.P.X.hom ≫ U.hom) ∧ LocallyOfFinitePresentation (B.P.X.hom ≫ U.hom) ∧ _
      exact ⟨inferInstance, inferInstance, ⟨fromP (B := B) s (𝟙 (total B.P))⟩⟩
  have hf : Flat (sigmaOver V).hom := IsZariskiLocalAtSource.sigmaDesc (P := @Flat) fun l => (h l).1
  have hl : LocallyOfFinitePresentation (sigmaOver V).hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) fun l => (h l).2.1
  have hs : Surjective (sigmaOver V).hom := by
    constructor
    intro x
    suffices ∃ l, x ∈ Set.range (V l).hom by
      obtain ⟨l,y,rfl⟩ := this
      exact ⟨(sigmaOverι V l).left y, by rw [← Scheme.Hom.comp_apply, Over.w]⟩
    rcases covered s x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · obtain ⟨z,rfl⟩ := B.P.surjective.surj y
      exact ⟨⟨true⟩,z,rfl⟩
    · obtain ⟨z,rfl⟩ := B.Q.surjective.surj y
      exact ⟨⟨false⟩,z,rfl⟩
  obtain ⟨z⟩ := sigma_section s B V (fun l => Classical.choice (h l).2.2)
  exact PresheafTorsor.OpenModel.globalModel (action s B) emb (families_sheaf s B) _ z

end Langlands.GroupScheme.FppfTorsor.Excision
