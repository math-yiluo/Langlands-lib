import Langlands.Representation.Parahoric.Level

/-! # Compatible open normal subgroups and quotient decompositions -/

noncomputable section

namespace Langlands.Parahoric
open scoped Pointwise
universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Pair.Hom
variable {H L L' : Type u} [Group H] [Group L] [Group L']
  [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace L']
  {ι : L →* G} {ι' : L' →* H} {D : Pair ι} {D' : Pair ι'} (F : D.Hom D')

/-- A point mapping into the target Levi has trivial outer coordinates there. -/
theorem coordinates (h : D'.IsProduct) (a : D.U) (l : L) (b : D.V) (t : L')
    (e : F.q (a.val * ι l * b.val) = ι' t) :
    F.q a.val = 1 ∧ F.qL l = t ∧ F.q b.val = 1 := by
  let a' : D'.U := ⟨F.q a.val, F.mapU ▸ Subgroup.mem_map_of_mem _ a.property⟩
  let b' : D'.V := ⟨F.q b.val, F.mapV ▸ Subgroup.mem_map_of_mem _ b.property⟩
  have eq : (a', F.qL l, b') = ((1 : D'.U), t, (1 : D'.V)) := by
    apply h.2.2.1
    change F.q a.val * ι' (F.qL l) * F.q b.val = 1 * ι' t * 1
    rwa [one_mul, mul_one, ← F.comm, ← map_mul, ← map_mul]
  exact ⟨congrArg (fun x => x.1.val) eq, congrArg (fun x => x.2.1) eq,
    congrArg (fun x => x.2.2.val) eq⟩

/-- Surjectivity on groups implies surjectivity on the middle factors. -/
theorem surjective_qL (h : D.IsProduct) (h' : D'.IsProduct) (hq : Function.Surjective F.q) :
    Function.Surjective F.qL := by
  intro t
  obtain ⟨g,hg⟩ := hq (ι' t)
  obtain ⟨⟨a,l,b⟩,rfl⟩ := h.2.2.2 g
  exact ⟨l, (F.coordinates h' a l b t hg).2.1⟩

/-- The kernel of a map between products factors along the three subgroups. -/
theorem kernel_factors (h : D.IsProduct) (h' : D'.IsProduct) (g : G) (hg : F.q g = 1) :
    ∃ a ∈ D.U, F.q a = 1 ∧ ∃ l : L, F.qL l = 1 ∧
      ∃ b ∈ D.V, F.q b = 1 ∧ a * ι l * b = g := by
  obtain ⟨⟨a,l,b⟩,rfl⟩ := h.2.2.2 g
  obtain ⟨ha,hl,hb⟩ := F.coordinates h' a l b 1 (hg.trans (map_one ι').symm)
  exact ⟨_, a.property, ha, l, hl, _, b.property, hb, rfl⟩

end Pair.Hom

namespace Iwahori

/-- An open normal subgroup with the induced decomposition. It need not be a
member of the given neighbourhood basis. -/
structure Level (I : Iwahori G) where
  K : Subgroup G
  isOpen : IsOpen (K : Set G)
  normal : K.Normal
  decomp : ((I.U ⊓ K : Subgroup G) : Set G) * ((I.L ⊓ K : Subgroup G) : Set G) *
    ((I.V ⊓ K : Subgroup G) : Set G) = K

attribute [instance] Level.normal

/-- Each member of the basis gives a compatible level. -/
def level (I : Iwahori G) (i : ℕ) : Level I :=
  ⟨I.K i, I.isOpen_K i, I.normal_K i, I.decomp i⟩

namespace Level
variable {I : Iwahori G} (P : Level I)

/-- Enlarge the basis by inserting the specified subgroup at index zero. -/
def prepend : Iwahori G where
  __ := I
  K := fun n => Nat.casesOn n P.K I.K
  isOpen_K := by rintro (_|i); exact P.isOpen; exact I.isOpen_K i
  normal_K := by rintro (_|i); exact P.normal; exact I.normal_K i
  decomp := by rintro (_|i); exact P.decomp; exact I.decomp i
  basis := by
    refine ⟨fun W => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨i, -, hi⟩ := I.basis.mem_iff.mp h
      exact ⟨i+1, trivial, hi⟩
    · rintro ⟨(_|i), -, hi⟩
      · exact Filter.mem_of_superset (P.isOpen.mem_nhds P.K.one_mem) hi
      · exact I.basis.mem_iff.mpr ⟨i, trivial, hi⟩

/-- Middle subgroup of the quotient, realized as an image. -/
abbrev levi : Subgroup (G ⧸ P.K) := I.L.map (QuotientGroup.mk' P.K)

/-- Image pair for this level. -/
abbrev pair : Pair P.levi.subtype := P.prepend.levelPair 0

variable [IsTopologicalGroup G]

instance discrete : DiscreteTopology (G ⧸ P.K) := QuotientGroup.discreteTopology P.isOpen

instance finite [CompactSpace G] : Finite (G ⧸ P.K) := finite_of_compact_of_discrete

theorem isProduct : P.pair.IsProduct := P.prepend.levelPair_isProduct 0

/-- The images give an actual Iwahori decomposition of the discrete quotient. -/
def quotient : Iwahori (G ⧸ P.K) where
  U := P.pair.U
  V := P.pair.V
  L := P.levi
  isClosed_U := P.isProduct.1
  isClosed_L := isClosed_discrete _
  isClosed_V := P.isProduct.2.1
  normU := fun l hl => P.pair.normU ⟨l,hl⟩
  normV := fun l hl => P.pair.normV ⟨l,hl⟩
  bijective := P.isProduct.2.2
  K := fun _ => ⊥
  isOpen_K := fun _ => isOpen_discrete _
  normal_K := fun _ => inferInstance
  basis := by
    refine ⟨fun W => ?_⟩
    simp [nhds_discrete]
  decomp := by intro i; simp

/-- The quotient map on groups and on middle subgroups. -/
abbrev hom : I.pair.Hom P.pair := P.prepend.levelHom 0

omit [IsTopologicalGroup G] in
theorem surjective : Function.Surjective P.hom.q := QuotientGroup.mk'_surjective P.K

omit [IsTopologicalGroup G] in
theorem surjectiveL : Function.Surjective P.hom.qL :=
  (QuotientGroup.mk' P.K).subgroupMap_surjective I.L

/-- Transition to a coarser level. -/
def transition (Q : Level I) (h : P.K ≤ Q.K) : P.pair.Hom Q.pair :=
  let R : Level P.prepend := ⟨Q.K, Q.isOpen, Q.normal, Q.decomp⟩
  R.prepend.changeHom (i := 0) (j := 1) h

theorem transition_surjective (Q : Level I) (h : P.K ≤ Q.K) :
    Function.Surjective (P.transition Q h).q := by
  intro x
  obtain ⟨g, rfl⟩ := Q.surjective x
  exact ⟨P.hom.q g, rfl⟩

theorem transition_q (Q : Level I) (h : P.K ≤ Q.K) (g : G) :
    (P.transition Q h).q (P.hom.q g) = Q.hom.q g := rfl

theorem transition_qL (Q : Level I) (h : P.K ≤ Q.K) (l : I.L) :
    (P.transition Q h).qL (P.hom.qL l) = Q.hom.qL l := rfl

end Level
end Iwahori
end Langlands.Parahoric
