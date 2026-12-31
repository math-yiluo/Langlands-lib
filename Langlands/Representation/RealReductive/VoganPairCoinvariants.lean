import Langlands.Representation.RealReductive.VoganMapCohomology

/-! # Coinvariants of a pair module by a stable Lie ideal -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z t
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- A Lie ideal invariant under the group of the pair. -/
structure StableIdeal (P : HarishChandraPair K L) where
  space : Submodule ℂ L
  group : ∀ k : K, ∀ x ∈ space, P.ad k x ∈ space
  bracket : ∀ a : L, ∀ x ∈ space, ⁅a,x⁆ ∈ space

namespace StableIdeal
variable (U : StableIdeal P) (X : ModuleRep.{u,v,w} P)

/-- The span of the images of the ideal acting on a module. -/
def images : Submodule ℂ X.Space := ⨆ a : U.space, LinearMap.range (X.lieAction a)

theorem mem_images {a : L} (ha : a ∈ U.space) (x : X.Space) : X.lieAction a x ∈ U.images X :=
  Submodule.mem_iSup_of_mem (⟨a,ha⟩ : U.space) (LinearMap.mem_range_self _ x)

theorem images_le {D : Submodule ℂ X.Space} (h : ∀ a ∈ U.space, ∀ x, X.lieAction a x ∈ D) :
    U.images X ≤ D := by
  apply iSup_le
  rintro a _ ⟨x,rfl⟩
  exact h a a.property x

theorem images_group (k : K) : U.images X ≤ (U.images X).comap (X.groupAction k) := by
  apply U.images_le
  intro a ha x
  change X.groupAction k (X.lieAction a x) ∈ U.images X
  rw [X.isGKModule.2.2.2]
  exact U.mem_images X (U.group k a ha) _

theorem images_lie (b : L) : U.images X ≤ (U.images X).comap (X.lieAction b) := by
  apply U.images_le
  intro a ha x
  have h := U.mem_images X (U.bracket b a ha) x
  rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply] at h
  exact (Submodule.sub_mem_iff_left _ (U.mem_images X ha (X.lieAction b x))).mp h

/-- The coinvariant module, carrying the induced actions of the same pair. -/
def coinvariants : ModuleRep.{u,v,w} P where
  Space := X.Space ⧸ U.images X
  groupAction := X.groupAction.quotient _ (U.images_group X)
  lieAction := quotientLieAction X.lieAction _ (U.images_lie X)
  isGKModule := isGKModule_quotient P X.isGKModule _ (U.images_group X) (U.images_lie X)

def projection : X.Space →ₗ[ℂ] (U.coinvariants X).Space := (U.images X).mkQ

theorem projection_intertwines : X.Intertwines (U.coinvariants X) (U.projection X) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem projection_surjective : Function.Surjective (U.projection X) := (U.images X).mkQ_surjective

theorem ker_projection : LinearMap.ker (U.projection X) = U.images X := (U.images X).ker_mkQ

/-- Triviality of the ideal action. -/
def Trivial : Prop := ∀ a ∈ U.space, ∀ x, X.lieAction a x = 0

theorem trivial_coinvariants : U.Trivial (U.coinvariants X) := by
  intro a ha y
  obtain ⟨x,rfl⟩ := U.projection_surjective X y
  change U.projection X (X.lieAction a x) = 0
  apply LinearMap.mem_ker.mp
  rw [U.ker_projection]
  exact U.mem_images X ha _

variable {U X} {Y : ModuleRep.{u,v,z} P} {Z : ModuleRep.{u,v,t} P}

def descend (hy : U.Trivial Y) (f : X.arrows Y) : (U.coinvariants X).arrows Y := by
  have h : U.images X ≤ LinearMap.ker f.val := by
    apply U.images_le
    intro a ha x
    rw [LinearMap.mem_ker,(arrows.intertwines f).2]
    exact hy a ha _
  refine ⟨(U.images X).liftQ f.val h,?_,?_⟩
  · intro k y
    obtain ⟨x,rfl⟩ := U.projection_surjective X y
    exact (arrows.intertwines f).1 k x
  · intro a y
    obtain ⟨x,rfl⟩ := U.projection_surjective X y
    exact (arrows.intertwines f).2 a x

theorem descend_projection (hy : U.Trivial Y) (f : X.arrows Y) (x : X.Space) :
    (descend hy f).val (U.projection X x) = f.val x := rfl

def map (U : StableIdeal P) {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.Intertwines Y f) :
    (U.coinvariants X).arrows (U.coinvariants Y) :=
  descend (U.trivial_coinvariants Y) ⟨_,(U.projection_intertwines Y).comp_map hf⟩

theorem map_projection (U : StableIdeal P) {f : X.Space →ₗ[ℂ] Y.Space} (hf : X.Intertwines Y f)
    (x : X.Space) : (U.map hf).val (U.projection X x) = U.projection Y (f x) := rfl

theorem lift (hp : IsProjectiveTest.{u,v,w,z} X) {T : ModuleRep.{u,v,z} P}
    (ht : U.Trivial T) {p : T.Space →ₗ[ℂ] Y.Space} (hi : T.Intertwines Y p)
    (f : (U.coinvariants X).arrows Y) (h : ∀ x, f.val x ∈ LinearMap.range p) :
    ∃ g : (U.coinvariants X).arrows T, p.comp g.val = f.val := by
  obtain ⟨g,hg⟩ := hp hi ((U.projection_intertwines X).pre _ f) (fun x => h _)
  refine ⟨descend ht g,LinearMap.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := U.projection_surjective X y
  exact LinearMap.congr_fun hg x

end StableIdeal
end Langlands.Archimedean.HarishChandraPair
