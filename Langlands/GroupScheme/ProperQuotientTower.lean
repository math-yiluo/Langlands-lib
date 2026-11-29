import Langlands.GroupScheme.KernelPair
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.FactoredKernel
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.FlatMorphismCharts

/-! # Properness in towers of fppf group quotients -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

section ProperKernel

variable {S : Scheme.{u}} {G Q : GroupScheme S}

/-- An fpqc group homomorphism with proper actual kernel is proper. -/
theorem isProper_of_proper_kernel (q : G ⟶ Q)
    [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    [QuasiCompact q.hom.hom.left] [IsProper (kernel q).X.hom] :
    IsProper q.hom.hom.left := by
  have hp : IsProper (fst G.X (kernel q).X).left := by
    change IsProper (pullback.fst G.X.hom (kernel q).X.hom)
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsProper) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (KernelPair.isPullback_scheme q) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp

end ProperKernel

section Tower

variable {S : Scheme.{u}} {G L H Q R RH : GroupScheme S}

/-- Properness passes up a tower of fppf quotients: if `G/L` and `L/H` are proper, then so
is `G/H`. -/
theorem isProper_of_tower (iL : L ⟶ G) (j : H ⟶ L) (qL : G ⟶ Q) (qH : G ⟶ RH) (r : L ⟶ R)
    (hiL : Mono iL.hom.hom)
    (hqL : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range iL) qL)
    (hqH : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (j ≫ iL)) qH)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) r)
    [QuasiCompact qH.hom.hom.left] [QuasiCompact r.hom.hom.left]
    [IsSeparated RH.X.hom] [LocallyOfFiniteType RH.X.hom]
    [QuasiCompact RH.X.hom] [IsProper Q.X.hom] [IsProper R.X.hom] :
    IsProper RH.X.hom := by
  have : Flat qH.hom.hom.left := hqH.1
  have : Surjective qH.hom.hom.left := hqH.2.1
  have : Flat qL.hom.hom.left := hqL.1
  have : Surjective qL.hom.hom.left := hqL.2.1
  have : Flat r.hom.hom.left := hr.1
  have : Surjective r.hom.hom.left := hr.2.1
  -- the kernel of `qH` is killed by `qL`
  have hk1 : kernelι qH ≫ qL = 0 := by
    apply (Grp.forget _).map_injective
    change (kernelι qH).hom.hom ≫ qL.hom.hom = 1
    apply (mem_range_kernelι_iff qL _).mp
    rw [hqL.2.2.2]
    have hx : (kernelι qH).hom.hom ∈
        (SubgroupFunctor.range (kernelι qH)).carrier (kernel qH).X :=
      SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    rw [hqH.2.2.2] at hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨y ≫ j.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hy]
  let π := FpqcHomDescent.hom qH qL hk1
  have hπ : qH ≫ π = qL := FpqcHomDescent.fac qH qL hk1
  have hπl : qH.hom.hom.left ≫ π.hom.hom.left = qL.hom.hom.left :=
    congrArg (fun φ : G ⟶ Q => φ.hom.hom.left) hπ
  have : Flat (qH.hom.hom.left ≫ π.hom.hom.left) := by rw [hπl]; infer_instance
  have : Flat π.hom.hom.left :=
    Langlands.AlgebraicGeometry.AlgebraicSpace.flat_of_surjective_flat_comp
      qH.hom.hom.left π.hom.hom.left
  have : Surjective (qH.hom.hom.left ≫ π.hom.hom.left) := by rw [hπl]; infer_instance
  have : Surjective π.hom.hom.left := Surjective.of_comp qH.hom.hom.left π.hom.hom.left
  have : QuasiCompact (π.hom.hom.left ≫ Q.X.hom) := by rw [Over.w π.hom.hom]; infer_instance
  have : QuasiCompact π.hom.hom.left := QuasiCompact.of_comp π.hom.hom.left Q.X.hom
  -- the kernel of `π` receives a surjection from `L`
  let m := FactoredKernel.map qL qH π hπ
  have hrepL : (SubgroupFunctor.range iL).IsRepresentedBy iL := ⟨hiL, rfl⟩
  have hrepK : (SubgroupFunctor.range iL).IsRepresentedBy (kernelι qL) :=
    ⟨inferInstance, hqL.2.2.2⟩
  let e : L ≅ kernel qL := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hrepL hrepK
  have he : e.hom ≫ kernelι qL = iL :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hrepL hrepK
  let t : L ⟶ kernel π := e.hom ≫ m
  have ht : t ≫ kernelι π = iL ≫ qH := by
    simp only [t, Category.assoc, m, FactoredKernel.map_comp]
    rw [← Category.assoc, he]
  have h0 : (kernelι r ≫ t) ≫ kernelι π = 0 ≫ kernelι π := by
    rw [zero_comp, Category.assoc, ht]
    apply (Grp.forget _).map_injective
    change (kernelι r).hom.hom ≫ iL.hom.hom ≫ qH.hom.hom = 1
    rw [← Category.assoc]
    apply (mem_range_kernelι_iff qH _).mp
    rw [hqH.2.2.2]
    have hx : (kernelι r).hom.hom ∈
        (SubgroupFunctor.range (kernelι r)).carrier (kernel r).X :=
      SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    rw [hr.2.2.2] at hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy]
  have hk2 : kernelι r ≫ t = 0 := by
    apply (Grp.forget _).map_injective
    apply (cancel_mono (kernelι π).hom.hom).mp
    change (kernelι r ≫ t).hom.hom ≫ (kernelι π).hom.hom =
      (0 : kernel r ⟶ kernel π).hom.hom ≫ (kernelι π).hom.hom
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h0]
  let σ := FpqcHomDescent.hom r t hk2
  have hσ : r ≫ σ = t := FpqcHomDescent.fac r t hk2
  have : Surjective t.hom.hom.left := by
    change Surjective (e.hom.hom.hom.left ≫ m.hom.hom.left)
    have : IsIso e.hom.hom.hom.left :=
      (Over.forget S).map_isIso ((Grp.forget (Over S)).map e.hom)
    infer_instance
  have hσl : r.hom.hom.left ≫ σ.hom.hom.left = t.hom.hom.left :=
    congrArg (fun φ : L ⟶ kernel π => φ.hom.hom.left) hσ
  have : Surjective (r.hom.hom.left ≫ σ.hom.hom.left) := by rw [hσl]; infer_instance
  have : Surjective σ.hom.hom.left := Surjective.of_comp r.hom.hom.left σ.hom.hom.left
  have : UniversallyClosed (σ.hom.hom.left ≫ (kernel π).X.hom) := by
    rw [Over.w σ.hom.hom]; infer_instance
  have : UniversallyClosed (kernel π).X.hom :=
    UniversallyClosed.of_comp_surjective σ.hom.hom.left (kernel π).X.hom
  have hkπ : (kernel π).X.hom = (kernelι π).hom.hom.left ≫ RH.X.hom :=
    (Over.w (kernelι π).hom.hom).symm
  have : IsSeparated (kernel π).X.hom := by rw [hkπ]; infer_instance
  have : LocallyOfFiniteType (kernel π).X.hom := by rw [hkπ]; infer_instance
  have : IsProper (kernel π).X.hom := ⟨⟩
  have : IsProper π.hom.hom.left := isProper_of_proper_kernel π
  rw [← Over.w π.hom.hom]
  infer_instance

end Tower

section Top

variable {k : Type u} [Field k]

/-- An fppf quotient of a group scheme by all of itself is proper. -/
theorem isProper_of_quotient_top {G Q : GroupScheme (Spec (CommRingCat.of k))} (q : G ⟶ Q)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (𝟙 G)) q)
    [IsSeparated Q.X.hom] [LocallyOfFiniteType Q.X.hom] : IsProper Q.X.hom := by
  have : Surjective q.hom.hom.left := hq.2.1
  have h1 : q.hom.hom = toUnit G.X ≫ η[Q.X] := by
    have hm : 𝟙 G.X ∈ (SubgroupFunctor.range (kernelι q)).carrier G.X := by
      rw [hq.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    have := (mem_range_kernelι_iff q (𝟙 G.X)).mp hm
    rw [Category.id_comp] at this
    exact this
  have h2 : q.hom.hom.left = (toUnit G.X).left ≫ η[Q.X].left :=
    congrArg (fun φ => φ.left) h1
  have : Surjective ((toUnit G.X).left ≫ η[Q.X].left) := by rw [← h2]; infer_instance
  have : Surjective η[Q.X].left := Surjective.of_comp (toUnit G.X).left η[Q.X].left
  have he : η[Q.X].left ≫ Q.X.hom = 𝟙 (Spec (CommRingCat.of k)) := η[Q.X].w
  have : UniversallyClosed (η[Q.X].left ≫ Q.X.hom) := by
    rw [he]; exact MorphismProperty.id_mem _ _
  have : UniversallyClosed Q.X.hom := UniversallyClosed.of_comp_surjective η[Q.X].left Q.X.hom
  exact ⟨⟩

end Top

end Langlands.GroupScheme
