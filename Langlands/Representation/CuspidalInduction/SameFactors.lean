import Langlands.Representation.CuspidalInduction.Stalk

/-! The actual purified family at all lower depths, its refinement maps,
variation and face identities. No compactness of the full stabilizer. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

theorem OrbitGroup.same {A B : OrbitGroup π} (h : A.H = B.H) : A = B := by
  cases A; cases B; congr

theorem Factors.same {A B : Factors π}
    (hk : A.K = B.K) (hu : A.U.H = B.U.H) (hq : A.Q.H = B.Q.H) : A = B := by
  have u := OrbitGroup.same hu
  have q := OrbitGroup.same hq
  cases A; cases B; congr

theorem central_match {K J : Subgroup G} {P Q : Module.End κ V} (h : K = J)
    (p : Central (π.comp K.subtype) P) (q : Central (π.comp J.subtype) Q)
    (e : P.range = Q.range) : P = Q := by
  subst J
  exact p.unique q e

end CuspidalInduction
