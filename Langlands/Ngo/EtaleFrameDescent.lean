import Langlands.Ngo.ToralTwistDilation

/-! # Descent of values computed in étale frames -/

open CategoryTheory AlgebraicGeometry Opposite
universe u v

namespace Langlands.Ngo.EtaleRightTorsor

variable {S : Scheme.{u}} {D : Type v} [Group D] (ρ : EtaleRightTorsor S D)
    {T Y : Over S}
    (m : ∀ {R : Over S}, (R ⟶ T) → ρ.F.obj (op R) → (R ⟶ Y))
    (hn : ∀ {R V : Over S} (i : V ⟶ R) (x : R ⟶ T) (s : ρ.F.obj (op R)),
      i ≫ m x s = m (i ≫ x) (ρ.F.map i.op s))
    (hc : ∀ {R : Over S} (x : R ⟶ T) (s : ρ.F.obj (op R)) (d : D),
      m x (ρ.act s (LocallyConstant.const R.left d)) = m x s)

include hn hc in
theorem value_eq_of_change {R : Over S} (x : R ⟶ T) (s t : ρ.F.obj (op R)) :
    m x s = m x t := by
  obtain ⟨d, rfl, _⟩ := ρ.simply_transitive t s
  ext1
  apply Scheme.hom_ext_of_forall
  intro z
  let U : R.left.Opens := ⟨{w | d w = d z}, d.isLocallyConstant.isOpen_fiber (d z)⟩
  refine ⟨U, show d z = d z from rfl, ?_⟩
  let i : Over.mk (U.ι ≫ R.hom) ⟶ R := Over.homMk U.ι rfl
  have hd : d.comap i.left.base.hom = LocallyConstant.const U.toScheme (d z) := by
    ext w
    exact w.property
  have h : i ≫ m x (ρ.act t d) = i ≫ m x t := by
    rw [hn, hn, ρ.restrict_act, hd]
    exact hc _ _ _
  exact congrArg CommaMorphism.left h

include hn hc in
/-- A natural family on framed tests invariant under constant changes of frame
descends uniquely, including on disconnected tests. -/
theorem descendValues :
    ∃! q : T ⟶ Y, ∀ {R : Over S} (x : R ⟶ T) (s : ρ.F.obj (op R)), x ≫ q = m x s := by
  let A : Sieve T :=
    { arrows := fun R _ => Nonempty (ρ.F.obj (op R))
      downward_closed := fun h i => h.map (ρ.F.map i.op) }
  have hA : A ∈ (Scheme.etaleTopology.over S) T := by
    obtain ⟨𝒰, h𝒰⟩ := (ρ.pullback T.hom).locally_nonempty
    rw [GrothendieckTopology.mem_over_iff]
    apply (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
    refine ⟨𝒰, ?_⟩
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff A (𝒰.f i)).mpr (h𝒰 i)
  let M : Presieve.FamilyOfElements (yoneda.obj Y) A.arrows :=
    fun _ x hx => m x (Classical.choice hx)
  have val {R : Over S} (x : R ⟶ T) (hx : A x) (s : ρ.F.obj (op R)) :
      M x hx = m x s := ρ.value_eq_of_change m hn hc x (Classical.choice hx) s
  have hM : M.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro R V x i hx
    let s : ρ.F.obj (op R) := Classical.choice hx
    rw [val _ _ (ρ.F.map i.op s), val x hx s]
    exact (hn i x s).symm
  let : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  obtain ⟨q, hq, hu⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj Y) A hA M hM
  refine ⟨q, ?_, fun q' hq' => hu q' ?_⟩
  · intro R x s
    exact (hq x (show A x from ⟨s⟩)).trans (val x ⟨s⟩ s)
  · intro R x hx
    exact hq' x (Classical.choice hx)

end Langlands.Ngo.EtaleRightTorsor
