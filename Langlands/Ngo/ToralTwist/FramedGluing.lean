import Langlands.Ngo.EtaleTwistMap

/-! # Gluing points specified on tests with an étale frame -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo.GradeDescent

variable {S : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)
  {T Y : Over S}

/-- The sieve of tests admitting a frame. -/
def framed (T : Over S) : Sieve T where
  arrows W _ := Nonempty (ρ.F.obj (op W))
  downward_closed := fun {_ _ _} h g => h.map (ρ.F.map g.op)

lemma framed_cover (T : Over S) : framed ρ T ∈ (Scheme.etaleTopology.over S) T := by
  obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
  rw [GrothendieckTopology.mem_over_iff]
  apply (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  exact (Sieve.overEquiv_iff _ (𝒰.f i)).mpr (h𝒰 i)

/-- Values on framed tests, compatible with restriction and constant frame changes. -/
structure Formula (T Y : Over S) where
  val {W : Over S} : (W ⟶ T) → ρ.F.obj (op W) → (W ⟶ Y)
  nat {W Z : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)) (h : Z ⟶ W) :
    h ≫ val g s = val (h ≫ g) (ρ.F.map h.op s)
  change {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)) (d : D) :
    val g (ρ.act s (LocallyConstant.const W.left d)) = val g s

variable {ρ}

namespace Formula

variable (m : Formula ρ T Y)

lemma independent {W : Over S} (g : W ⟶ T) (s t : ρ.F.obj (op W)) :
    m.val g s = m.val g t := by
  obtain ⟨d, rfl, _⟩ := ρ.simply_transitive t s
  ext1
  apply Scheme.hom_ext_of_forall
  intro z
  let U : W.left.Opens := ⟨{w | d w = d z}, d.isLocallyConstant.isOpen_fiber (d z)⟩
  refine ⟨U, show d z = d z from rfl, ?_⟩
  let i : Over.mk (U.ι ≫ W.hom) ⟶ W := Over.homMk U.ι rfl
  have hd : d.comap i.left.base.hom = LocallyConstant.const U.toScheme (d z) := by
    ext w
    exact w.property
  have he : i ≫ m.val g (ρ.act t d) = i ≫ m.val g t := by
    rw [m.nat, m.nat, ρ.restrict_act, hd]
    exact m.change _ _ (d z)
  exact congrArg CommaMorphism.left he

lemma existsUnique : ∃! y : T ⟶ Y, ∀ {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)),
    g ≫ y = m.val g s := by
  let F : Presieve.FamilyOfElements (yoneda.obj Y) (framed ρ T).arrows :=
    fun _ g hg => m.val g (Classical.choice hg)
  have hf {W : Over S} (g : W ⟶ T) (hg : framed ρ T g) (s : ρ.F.obj (op W)) :
      F g hg = m.val g s := m.independent g _ s
  have hc : F.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro W Z g h hg
    let s : ρ.F.obj (op W) := Classical.choice hg
    rw [hf _ _ (ρ.F.map h.op s), hf g hg s]
    exact (m.nat g s h).symm
  let : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  obtain ⟨y, hy, hu⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj Y) _ (framed_cover ρ T) F hc
  refine ⟨y, ?_, fun z hz => hu z ?_⟩
  · intro W g s
    exact (hy g ⟨s⟩).trans (hf g _ s)
  · intro W g hg
    exact (hz g (Classical.choice hg)).trans (hf g hg _).symm

end Formula

lemma framed_ext (ρ : EtaleRightTorsor S D) {x y : T ⟶ Y}
    (h : ∀ {W : Over S} (g : W ⟶ T) (_ : ρ.F.obj (op W)), g ≫ x = g ≫ y) : x = y := by
  let m : Formula ρ T Y := { val := fun g _ => g ≫ y, nat := by intros; simp, change := by intros; rfl }
  exact m.existsUnique.unique h (fun _ _ => rfl)

/-- Coordinates on the points of a representing scheme over the base. -/
structure Model (F : Over S → Type u) (res : ∀ {T W : Over S}, (W ⟶ T) → F T → F W) where
  obj : Over S
  point (T : Over S) : (T ⟶ obj) ≃ F T
  nat {T W : Over S} (g : W ⟶ T) (x : T ⟶ obj) : point W (g ≫ x) = res g (point T x)

namespace Model

variable {F : Over S → Type u} {res : ∀ {T W : Over S}, (W ⟶ T) → F T → F W}
  (P : Model F res)

lemma symm_nat {W : Over S} (g : W ⟶ T) (x : F T) :
    g ≫ (P.point T).symm x = (P.point W).symm (res g x) := by
  apply (P.point W).injective
  rw [P.nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include P in
lemma ext_on (ρ : EtaleRightTorsor S D) {x y : F T}
    (h : ∀ {W : Over S} (g : W ⟶ T) (_ : ρ.F.obj (op W)), res g x = res g y) : x = y := by
  apply (P.point T).symm.injective
  apply framed_ext ρ
  intro W g s
  rw [P.symm_nat, P.symm_nat, h g s]

include P in
lemma glue (ρ : EtaleRightTorsor S D)
    (y : ∀ {W : Over S}, (W ⟶ T) → ρ.F.obj (op W) → F W)
    (hn : ∀ {W Z : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)) (b : Z ⟶ W),
      res b (y g s) = y (b ≫ g) (ρ.F.map b.op s))
    (hc : ∀ {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)) (d : D),
      y g (ρ.act s (LocallyConstant.const W.left d)) = y g s) :
    ∃ z : F T, ∀ {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)), res g z = y g s := by
  let m : Formula ρ T P.obj :=
    { val := fun {W} g s => (P.point W).symm (y g s)
      nat := by intros; rw [P.symm_nat, hn]
      change := by intros; rw [hc] }
  obtain ⟨z, hz, -⟩ := m.existsUnique
  refine ⟨P.point T z, ?_⟩
  intro W g s
  rw [← P.nat, hz g s]
  exact Equiv.apply_symm_apply _ _

end Model

end Langlands.Ngo.GradeDescent
